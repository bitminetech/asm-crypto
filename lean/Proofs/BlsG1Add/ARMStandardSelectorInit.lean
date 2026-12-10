import Proofs.BlsG1Add.ARMSelectorPrepare
import Proofs.BlsG1Add.ARMStandardSelectCall

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure PrepareTranscript (base : Word) (s : State) (events : List InstructionObservation) : Prop where
  stages : ∃ a b c d,
    Replay (Image.selector.program base) s predicateCode a (predicates s) ∧
    Replay (Image.selector.program base) (predicates s) poolLoad b (poolEntry s) ∧
    Replay (Image.selector.program base) (poolEntry s) materialize c (didFill s) ∧
    Replay (Image.selector.program base) (didFill s) loopSetup d (readyLoop s) ∧
    events = a ++ b ++ c ++ d

theorem run_preparation {base : Word} {s : State} (rights : PredicateRights s)
    (fill : FillRights (poolEntry s))
    (one : (readWords (poolEntry s).mem (poolPtr (poolEntry s))).value = 2^384%modulus)
    (fixed : s.pc = selectorBase base + 8#64) (live : s.status = .Running)
    (loaded : (Image.selector.program base).CodeLoaded s.mem) :
    ∃ events, FamilyPath base s events (readyLoop s) ∧
      PrepareTranscript base s events ∧ SelectorPrepared s (predicates s) (readyLoop s) := by
  have flags := predicate_facts s rights
  have pool := locate_pool (predicates s)
  have poolPC : (poolEntry s).pc = (predicates s).pc + 12#64 := pool.2.2.2.1
  have emit : FillFacts (poolEntry s) (didFill s) 3 := by
    change FillFacts (poolEntry s) (runDecoded materialize (poolEntry s)) 3
    rw [materialize_pairs]
    exact fill_result _ fill 3 (by decide)
  have finish := setup_loop (didFill s)
  have before : s.pc = selectorBase base + BitVec.ofNat 64 8 := fixed
  have predicateLive := flags.effect.live.trans live
  obtain ⟨a, ra⟩ := fragment_replay predicate_image before loaded predicateLive
  have pa := to_family_path (replay_linked (routine := .selector) ra (checkStraightLine_permitted predicate_image))
  have at288 : (predicates s).pc = selectorBase base + BitVec.ofNat 64 296 := by rw [flags.effect.pc, fixed, BitVec.add_assoc]; rfl
  have poolLive := pool.2.2.2.2.trans predicateLive
  obtain ⟨b, rb⟩ := fragment_replay pool_site at288 (pa.keeps_code loaded) poolLive
  have pb := to_family_path (replay_linked (routine := .selector) rb (checkStraightLine_permitted pool_site))
  have at300 : (poolEntry s).pc = selectorBase base + BitVec.ofNat 64 308 := by
    rw [poolPC, at288, BitVec.add_assoc]
    rfl
  have fillLive := emit.live.trans poolLive
  obtain ⟨c, rc⟩ := fragment_replay materialize_site at300 (pb.keeps_code (pa.keeps_code loaded)) fillLive
  have pc := to_family_path (replay_linked (routine := .selector) rc (checkStraightLine_permitted materialize_site))
  have at360 : (didFill s).pc = selectorBase base + BitVec.ofNat 64 368 := by
    rw [emit.pc, at300, BitVec.add_assoc]
    rfl
  have setupLive := finish.effect.live.trans fillLive
  obtain ⟨d, rd⟩ := fragment_replay loop_setup_site at360
    (pc.keeps_code (pb.keeps_code (pa.keeps_code loaded))) setupLive
  have pd := to_family_path (replay_linked (routine := .selector) rd (checkStraightLine_permitted loop_setup_site))
  exact ⟨_, ((pa.append pb).append pc).append pd, ⟨_, _, _, _, ra, rb, rc, rd, rfl⟩, prepared s rights fill one⟩

end Crypto.BlsG1Add.Standard.ARM64
