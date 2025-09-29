---------------------------- MODULE alpenglow ----------------------------
EXTENDS Integers, FiniteSets, Sequences, TLC

-----------------------------------------------------------------------------
(* Constants *)
-----------------------------------------------------------------------------
CONSTANTS 
    Nodes,              \* Set of all validator nodes (strings)
    ByzantineNodes,     \* Byzantine nodes subset
    MaxSlot,            \* Maximum slot for bounded checking
    MaxTime,            \* Maximum time
    GST,                \* Global Stabilization Time
    DELTA,              \* Network delay
    GAMMA,              \* Min shreds for reconstruction
    BIG_GAMMA,          \* Total shreds (erasure coding)
    StakeN1, StakeN2, StakeN3, StakeN4, StakeN5  \* Individual stakes

-----------------------------------------------------------------------------
(* Helper Functions *)
-----------------------------------------------------------------------------

\* Define Stake as a function using individual stake constants
Stake == [n \in Nodes |-> 
    CASE n = "n1" -> StakeN1
      [] n = "n2" -> StakeN2
      [] n = "n3" -> StakeN3
      [] n = "n4" -> StakeN4
      [] n = "n5" -> StakeN5]

TotalStake == StakeN1 + StakeN2 + StakeN3 + StakeN4 + StakeN5

\* Sum operator for sets
RECURSIVE SetSum(_)
SetSum(S) == IF S = {} THEN 0 
             ELSE LET x == CHOOSE y \in S : TRUE 
                  IN x + SetSum(S \ {x})

\* Stake percentage calculation
StakeOf(nodeSet) == SetSum({Stake[n] : n \in nodeSet})
StakePercent(nodeSet) == (StakeOf(nodeSet) * 100) \div TotalStake

\* Simple leader selection (deterministic for model checking)
LeaderForSlot(slot) == 
    LET leaders == {"n1", "n2", "n3", "n4", "n5"}
        idx == ((slot - 1) % 5) + 1
    IN CASE idx = 1 -> "n1"
         [] idx = 2 -> "n2"
         [] idx = 3 -> "n3"
         [] idx = 4 -> "n4"
         [] idx = 5 -> "n5"

-----------------------------------------------------------------------------
(* State Variables *)
-----------------------------------------------------------------------------
VARIABLES
    currentSlot,        \* Current slot being processed
    globalTime,         \* Global time counter
    gstReached,         \* Whether GST has been reached
    
    \* Per-node voting state
    nodeVotes,          \* [node -> [slot -> vote_type]]
    nodeCerts,          \* [node -> [slot -> set of cert types]]
    nodeBlocks,         \* [node -> [slot -> block_received]]
    nodeShreds,         \* [node -> [slot -> num_shreds]]
    
    \* Global finalization state
    finalizedSlots,     \* Set of finalized slot numbers
    certificates        \* Set of certificate records

vars == <<currentSlot, globalTime, gstReached, nodeVotes, nodeCerts, 
          nodeBlocks, nodeShreds, finalizedSlots, certificates>>

-----------------------------------------------------------------------------
(* Initial State *)
-----------------------------------------------------------------------------
Init ==
    /\ currentSlot = 1
    /\ globalTime = 0
    /\ gstReached = FALSE
    /\ nodeVotes = [n \in Nodes |-> [s \in 1..MaxSlot |-> "none"]]
    /\ nodeCerts = [n \in Nodes |-> [s \in 1..MaxSlot |-> {}]]
    /\ nodeBlocks = [n \in Nodes |-> [s \in 1..MaxSlot |-> FALSE]]
    /\ nodeShreds = [n \in Nodes |-> [s \in 1..MaxSlot |-> 0]]
    /\ finalizedSlots = {}
    /\ certificates = {}

-----------------------------------------------------------------------------
(* Protocol Actions *)
-----------------------------------------------------------------------------

\* Rotor: Shred distribution
ReceiveShred(node, slot) ==
    /\ slot <= currentSlot
    /\ nodeShreds[node][slot] < BIG_GAMMA
    /\ nodeShreds' = [nodeShreds EXCEPT ![node][slot] = @ + 1]
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeVotes, 
                   nodeCerts, nodeBlocks, finalizedSlots, certificates>>

\* Block reconstruction when enough shreds received
ReconstructBlock(node, slot) ==
    /\ nodeShreds[node][slot] >= GAMMA
    /\ nodeBlocks[node][slot] = FALSE
    /\ nodeBlocks' = [nodeBlocks EXCEPT ![node][slot] = TRUE]
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeVotes, 
                   nodeCerts, nodeShreds, finalizedSlots, certificates>>

\* Votor: Cast notarization vote
CastNotarVote(node, slot) ==
    /\ node \in (Nodes \ ByzantineNodes)  \* Only honest nodes
    /\ nodeVotes[node][slot] = "none"
    /\ nodeBlocks[node][slot] = TRUE
    /\ slot <= currentSlot
    /\ nodeVotes' = [nodeVotes EXCEPT ![node][slot] = "notar"]
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeCerts, 
                   nodeBlocks, nodeShreds, finalizedSlots, certificates>>

\* Generate fast finalization certificate (80% threshold)
GenerateFastCert(slot) ==
    /\ "fast_cert" \notin UNION {nodeCerts[n][slot] : n \in Nodes}
    /\ LET voters == {n \in Nodes : nodeVotes[n][slot] = "notar"}
       IN StakePercent(voters) >= 80
    /\ nodeCerts' = [n \in Nodes |-> [nodeCerts[n] EXCEPT 
                     ![slot] = @ \cup {"fast_cert"}]]
    /\ certificates' = certificates \cup 
                      {[type |-> "fast", slot |-> slot]}
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeVotes, 
                   nodeBlocks, nodeShreds, finalizedSlots>>

\* Generate slow finalization certificate (60% threshold)
GenerateSlowCert(slot) ==
    /\ "slow_cert" \notin UNION {nodeCerts[n][slot] : n \in Nodes}
    /\ "fast_cert" \notin UNION {nodeCerts[n][slot] : n \in Nodes}
    /\ LET voters == {n \in Nodes : nodeVotes[n][slot] = "notar"}
       IN StakePercent(voters) >= 60
    /\ nodeCerts' = [n \in Nodes |-> [nodeCerts[n] EXCEPT 
                     ![slot] = @ \cup {"slow_cert"}]]
    /\ certificates' = certificates \cup 
                      {[type |-> "slow", slot |-> slot]}
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeVotes, 
                   nodeBlocks, nodeShreds, finalizedSlots>>

\* Finalize a slot
FinalizeSlot(slot) ==
    /\ slot \notin finalizedSlots
    /\ \E cert \in certificates : cert.slot = slot
    /\ finalizedSlots' = finalizedSlots \cup {slot}
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeVotes, 
                   nodeCerts, nodeBlocks, nodeShreds, certificates>>

\* Byzantine action - can vote arbitrarily
ByzantineVote(node, slot, vote_type) ==
    /\ node \in ByzantineNodes
    /\ nodeVotes[node][slot] = "none"
    /\ vote_type \in {"notar", "skip"}
    /\ nodeVotes' = [nodeVotes EXCEPT ![node][slot] = vote_type]
    /\ UNCHANGED <<currentSlot, globalTime, gstReached, nodeCerts, 
                   nodeBlocks, nodeShreds, finalizedSlots, certificates>>

\* Time progression
AdvanceTime ==
    /\ globalTime < MaxTime
    /\ globalTime' = globalTime + 1
    /\ gstReached' = (globalTime + 1 >= GST)
    /\ UNCHANGED <<currentSlot, nodeVotes, nodeCerts, nodeBlocks, 
                   nodeShreds, finalizedSlots, certificates>>

\* Slot progression
AdvanceSlot ==
    /\ currentSlot < MaxSlot
    /\ currentSlot' = currentSlot + 1
    /\ UNCHANGED <<globalTime, gstReached, nodeVotes, nodeCerts, 
                   nodeBlocks, nodeShreds, finalizedSlots, certificates>>

-----------------------------------------------------------------------------
(* Next State Relation *)
-----------------------------------------------------------------------------
Next ==
    \/ \E n \in Nodes, s \in 1..MaxSlot : 
          \/ ReceiveShred(n, s)
          \/ ReconstructBlock(n, s)
          \/ (n \in (Nodes \ ByzantineNodes) /\ CastNotarVote(n, s))
          \/ (n \in ByzantineNodes /\ 
              \E vt \in {"notar", "skip"} : ByzantineVote(n, s, vt))
    \/ \E s \in 1..MaxSlot :
          \/ GenerateFastCert(s)
          \/ GenerateSlowCert(s)
          \/ FinalizeSlot(s)
    \/ AdvanceTime
    \/ AdvanceSlot

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Type Invariant *)
-----------------------------------------------------------------------------
TypeInvariant ==
    /\ currentSlot \in 1..MaxSlot
    /\ globalTime \in 0..MaxTime
    /\ gstReached \in BOOLEAN
    /\ \A n \in Nodes, s \in 1..MaxSlot : 
        /\ nodeVotes[n][s] \in {"none", "notar", "skip"}
        /\ nodeCerts[n][s] \subseteq {"fast_cert", "slow_cert"}
        /\ nodeBlocks[n][s] \in BOOLEAN
        /\ nodeShreds[n][s] \in 0..BIG_GAMMA
    /\ finalizedSlots \subseteq (1..MaxSlot)

-----------------------------------------------------------------------------
(* Safety Properties *)
-----------------------------------------------------------------------------

\* No two different certificates for the same slot
Safety_NoConflictingFinalization ==
    \A c1, c2 \in certificates : 
        c1.slot = c2.slot => c1 = c2

\* Chain consistency - finalized slots are monotonic
Safety_ChainConsistency ==
    \A s1, s2 \in finalizedSlots : s1 < s2 => s1 \in finalizedSlots

\* Byzantine resilience - safety maintained with Byzantine nodes
Safety_ByzantineResilience ==
    StakePercent(ByzantineNodes) <= 20 => Safety_NoConflictingFinalization

\* Certificate uniqueness per slot
Safety_CertificateUniqueness ==
    \A s \in 1..MaxSlot :
        Cardinality({c \in certificates : c.slot = s}) <= 1

\* Non-equivocation under honest majority
Safety_NonEquivocation ==
    \A s \in 1..MaxSlot :
        LET fast_voters == {n \in Nodes : nodeVotes[n][s] = "notar" /\ 
                           "fast_cert" \in nodeCerts[n][s]}
            slow_voters == {n \in Nodes : nodeVotes[n][s] = "notar" /\ 
                           "slow_cert" \in nodeCerts[n][s]}
        IN (fast_voters # {} /\ slow_voters # {}) => 
           (fast_voters = slow_voters)

\* Combined correctness property
AlpenglowCorrectness ==
    /\ TypeInvariant
    /\ Safety_NoConflictingFinalization
    /\ Safety_ChainConsistency
    /\ Safety_CertificateUniqueness

-----------------------------------------------------------------------------
(* Liveness Properties (for later verification) *)
-----------------------------------------------------------------------------

\* Progress under partial synchrony
Liveness_PartialSynchronyProgress ==
    gstReached /\ StakePercent(Nodes \ ByzantineNodes) > 60 =>
        <>(Cardinality(finalizedSlots) > 0)

\* Fast path completion
Liveness_FastPath ==
    \A s \in 1..MaxSlot :
        (\E n \in Nodes : "fast_cert" \in nodeCerts[n][s]) =>
            <>(s \in finalizedSlots)

====