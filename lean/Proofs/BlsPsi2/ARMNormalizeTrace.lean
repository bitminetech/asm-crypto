import Proofs.BlsPsi2.ARMNormalizeMany

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)

def normEvents (pc sp src dst : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => normEvents pc sp src dst n ++
    normalizePairEvents (pc+BitVec.ofNat 64 (16*n)) sp (src+BitVec.ofNat 64 (16*n)) (dst+BitVec.ofNat 64 (16*n))

theorem norm_pair_decoded (i : Fin 3) :
    checkStraightLine (routineImage arm64Instructions) (288+16 * i.val) normalizePair = true := by
  rcases i with ⟨i,hi⟩
  change checkStraightLine (routineImage arm64Instructions) (288+16 * i) normalizePair = true
  interval_cases i <;> clear hi <;> decide +kernel

attribute [local irreducible] normMany in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem norm_linked {base : Address} {s : State} (pc : s.pc = base+288#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : NormRights s) (n : Nat) (fits : n ≤ 3) :
    LinkedExecution (imageAt base) s (normEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) n)
      (normMany s n) := by
  induction n with
  | zero => rw [normMany]; exact .nil s live
  | succ n ih =>
    let t := normMany s n
    let i : Fin 3 := ⟨n,by omega⟩
    have head := ih (by omega)
    have progress := normalize_many s rights n (by omega)
    have can := norm_pair_rights rights progress (by omega)
    have place : t.pc = base+BitVec.ofNat 64 (288+16 * i.val) := by
      rw [show t.pc = _ from progress.pc, pc, BitVec.ofNat_add,BitVec.add_assoc]
    have active : (runDecoded normalizePair t).status = .Running := by
      rw [normalize_pair t can]
      exact progress.live.trans live
    obtain ⟨trace,proof⟩ := fragment_replay (norm_pair_decoded i) place (head.keeps_code loaded) active
    have last : LinkedExecution (imageAt base) t trace (runDecoded normalizePair t) :=
      @replay_linked Image (imageAt base) Image.wrapper t _ normalizePair trace proof
        (checkStraightLine_permitted (norm_pair_decoded i))
    rw [proof.decoded_events, normalize_pair_events t can,progress.pc,progress.stack,progress.src,progress.dst] at last
    rw [normMany]
    exact head.append last

end Crypto.BlsPsi2.ARM64
