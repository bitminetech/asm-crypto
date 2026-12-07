import Proofs.BlsPsi.ARMHead
import Proofs.BlsPsi.ARMLinked
import Proofs.BlsPsi2.ARMScanLinked

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsPsi2.ARM64 (gather gatherMany gatherEvents gather_effect gather_events Gathered gathered scanEvents)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem scan_linked {base : Address} {s : State} (entry : s.pc = base+48#64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : ∀ (i : Fin 6),
      s.mem.canRead (s.readReg64 .x12+BitVec.ofNat 64 (Nat.mul 16 (Fin.val i))) 8 = true ∧
      s.mem.canRead (s.readReg64 .x12+BitVec.ofNat 64 (Nat.mul 16 (Fin.val i))+8#64) 8 = true)
    (n : Nat) (fits : n ≤ 6) :
    LinkedExecution (imageAt base) s (scanEvents s.pc s.sp (s.readReg64 .x12) n) (gatherMany s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let t := gatherMany s n
    have early := ih (by omega)
    have progress : Gathered s t n := gathered s n
    let idx : Fin 6 := ⟨n,by omega⟩
    have pc : t.pc = base+BitVec.ofNat 64 (48 + Nat.mul 12 (Fin.val idx)) := by
      rw [progress.pc, entry, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have a : t.mem.canRead (t.readReg64 .x12) 8 = true := by
      rw [progress.mem,progress.src]; exact (rights idx).1
    have b : t.mem.canRead (t.readReg64 .x12+8#64) 8 = true := by
      rw [progress.mem,progress.src]; exact (rights idx).2
    have done : (runDecoded gather t).status = .Running := by
      rw [gather_effect t a b]
      exact progress.active.trans live
    obtain ⟨events,path⟩ := fragment_replay (scan_checked idx) pc (early.keeps_code loaded) done
    have localRun : LinkedExecution (imageAt base) t events (runDecoded gather t) :=
      @replay_linked Image (imageAt base) Image.wrapper t (runDecoded gather t) gather events path
        (checkStraightLine_permitted (scan_checked idx))
    rw [path.decoded_events,gather_events t a b,progress.pc,progress.sp,progress.src,
      gather_effect t a b] at localRun
    exact early.append localRun

end Crypto.BlsPsi.ARM64
