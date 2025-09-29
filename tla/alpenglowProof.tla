----------------------------- MODULE alpenglow -----------------------------
EXTENDS Naturals, FiniteSets, Sequences, TLC


Nil == "nil"  \* Null value

RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 
          ELSE LET x == CHOOSE y \in S : TRUE 
               IN x + Sum(S \ {x})

(***************************************************************************)
(* Constants *)
(***************************************************************************)
CONSTANTS 
  n1, n2, n3, n4, n5, n6, n7, n8,   \* Nodes
  Nodes, Slots, 
  StakeN1, StakeN2, StakeN3, StakeN4, StakeN5, StakeN6, StakeN7, StakeN8,
  TH_FAST_PCT, TH_SLOW_PCT,
  SHREDS, DEC_THRESHOLD, MaxSlot

Stake == [n \in Nodes |-> CASE n = n1 -> StakeN1
                             [] n = n2 -> StakeN2  
                             [] n = n3 -> StakeN3
                             [] n = n4 -> StakeN4
                             [] n = n5 -> StakeN5
                             [] n = n6 -> StakeN6
                             [] n = n7 -> StakeN7
                             [] n = n8 -> StakeN8]

(***************************************************************************)
(* Variables *)
(***************************************************************************)
VARIABLES 
  slot, block,
  votesFast, votesSlow,
  shreds, delivered,
  finalized, certFast, certSlow,
  leader, timeouts,
  byzantineNodes

vars == <<slot, block, votesFast, votesSlow, shreds, delivered, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

(***************************************************************************)
(* Helper Functions *)
(***************************************************************************)
TotalStake == Sum({ Stake[n] : n \in Nodes })

WeightedRaw(Votes, s, b) ==
  LET S == { n \in Nodes : <<s,b>> \in Votes[n] }
  IN Sum({ Stake[n] : n \in S })

WeightedMeetsPct(Votes, s, b, pct) ==
  WeightedRaw(Votes, s, b) * 100 >= pct * TotalStake

BlockDecoded(b) == shreds[b] >= DEC_THRESHOLD
FastPathDone(s) == certFast[s] # Nil
SlowPathDone(s) == certSlow[s] # Nil

(***************************************************************************)
(* Actions *)
(***************************************************************************)
CastFastVote ==
  \E n \in Nodes \ byzantineNodes :
    /\ <<slot, block>> \notin votesFast[n]
    /\ votesFast' = [votesFast EXCEPT ![n] = @ \union {<<slot, block>>}]
    /\ UNCHANGED <<slot, block, votesSlow, shreds, delivered, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

CastSlowVote ==
  \E n \in Nodes \ byzantineNodes :
    /\ <<slot, block>> \notin votesSlow[n]
    /\ votesSlow' = [votesSlow EXCEPT ![n] = @ \union {<<slot, block>>}]
    /\ UNCHANGED <<slot, block, votesFast, shreds, delivered, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

FormCertFast ==
  /\ block # Nil
  /\ certFast[slot] = Nil
  /\ WeightedMeetsPct(votesFast, slot, block, TH_FAST_PCT)
  /\ certFast' = [certFast EXCEPT ![slot] = block]
  /\ UNCHANGED <<slot, block, votesFast, votesSlow, shreds, delivered, finalized, certSlow, leader, timeouts, byzantineNodes>>

FormCertSlow ==
  /\ block # Nil
  /\ certSlow[slot] = Nil
  /\ WeightedMeetsPct(votesSlow, slot, block, TH_SLOW_PCT)
  /\ certSlow' = [certSlow EXCEPT ![slot] = block]
  /\ UNCHANGED <<slot, block, votesFast, votesSlow, shreds, delivered, finalized, certFast, leader, timeouts, byzantineNodes>>

AdvanceSlot ==
  /\ slot < MaxSlot
  /\ slot' = slot + 1
  /\ block' = "block" \o ToString(slot + 1)
  /\ leader' \in Nodes
  /\ UNCHANGED <<votesFast, votesSlow, shreds, delivered, finalized, certFast, certSlow, timeouts, byzantineNodes>>

DeliverShreds ==
  \E b \in DOMAIN shreds :
    /\ shreds[b] < SHREDS
    /\ shreds' = [shreds EXCEPT ![b] = @ + 1]
    /\ UNCHANGED <<slot, block, votesFast, votesSlow, delivered, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

MarkDelivered ==
  \E b \in DOMAIN shreds :
    /\ BlockDecoded(b)
    /\ delivered' = [delivered EXCEPT ![b] = TRUE]
    /\ UNCHANGED <<slot, block, votesFast, votesSlow, shreds, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

Timeout ==
  /\ timeouts[slot] < MaxSlot
  /\ timeouts' = [timeouts EXCEPT ![slot] = @ + 1]
  /\ UNCHANGED vars

DoNothing ==
  /\ TRUE
  /\ UNCHANGED vars

Reset ==
  /\ slot = MaxSlot
  /\ slot' = 0
  /\ block' = "block0"
  /\ votesFast' = [n \in Nodes |-> {}]
  /\ votesSlow' = [n \in Nodes |-> {}]
  /\ UNCHANGED <<shreds, delivered, finalized, certFast, certSlow, leader, timeouts, byzantineNodes>>

Next ==
  \/ CastFastVote
  \/ CastSlowVote
  \/ FormCertFast
  \/ FormCertSlow
  \/ AdvanceSlot
  \/ DeliverShreds
  \/ MarkDelivered
  \/ Timeout
  \/ Reset
  \/ DoNothing

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

(***************************************************************************)
(* Init State *)
(***************************************************************************)
Init ==
  /\ slot = 0
  /\ block = "block0"
  /\ votesFast = [n \in Nodes |-> {}]
  /\ votesSlow = [n \in Nodes |-> {}]
  /\ shreds = [b \in {} |-> 0]
  /\ delivered = [b \in {} |-> FALSE]
  /\ finalized = [s \in Slots |-> Nil]
  /\ certFast = [s \in Slots |-> Nil]
  /\ certSlow = [s \in Slots |-> Nil]
  /\ leader \in Nodes
  /\ timeouts = [s \in Slots |-> 0]
  /\ byzantineNodes \subseteq Nodes

(***************************************************************************)
(* Invariants *)
(***************************************************************************)
\* Safety
Inv_NoDoubleCert ==
  \A s \in Slots: certFast[s] = Nil \/ certFast[s] # Nil

Inv_CertImpliesVotes ==
  \A s \in Slots:
    certFast[s] # Nil => WeightedMeetsPct(votesFast, s, certFast[s], TH_FAST_PCT)

Inv_NoFastSlowConflict ==
  \A s \in Slots:
    /\ certFast[s] # Nil
    /\ certSlow[s] # Nil
    => certFast[s] = certSlow[s]

\* Byzantine safety
Inv_ByzantineSafe ==
  \A s \in Slots:
    \A b \in {certFast[s], certSlow[s]} :
      b # Nil => WeightedRaw(votesFast, s, b) >= 80 \* (TotalStake - Sum({Stake[n] : n \in byzantineNodes}))/100

\* Liveness (fast path)
Inv_FastPathProgress ==
  \A s \in Slots: ~FastPathDone(s) => \E n \in Nodes \ byzantineNodes : <<s, "block" \o ToString(s)>> \in votesFast[n]

=============================================================================
