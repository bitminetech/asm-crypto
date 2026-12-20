import Proofs.BlsFastAggregateVerifyCached.RISCVShift

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift

open Crypto.Baseline (Address)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsAggregateKeys.RISCV64 (copied Copied repeatWord transferTrace transfer_public copy_prefix transfer testLimit)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Poly1305.RISCV64 (CodeGrants)

open Crypto.BlsAggregateKeys.RISCV64 (copy_grants)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar) in
def startCode := [scalar (.addi 12 2 144) 2,scalar (.add 13 0 2) 2,scalar (.addi 14 2 144) 2]

open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar) in
def bodyCode := [scalar (.load .double 15 12 0) 2,scalar (.store .double 15 13 0) 2,
  scalar (.addi 12 12 8) 2,scalar (.addi 13 13 8) 2,scalar (.branch .ne 13 14 (-8)) 4]

theorem shift_sites :
    checkFragment 362 startCode = true ∧ checkFragment 368 bodyCode = true := by decide +kernel

theorem transfer_path (base : Addr) (s : CPU)
    (code : CodeLoadedAt base s)
    (executable : CodeGrants riscvInstructions base s)
    (pc : s.pc = base + 368#64)
    (rights : ∀ i < 18,
      (Access.read (s.reg 12 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 13 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (proved : ∀ i ≤ 18, Copied s (copied s i) i) (n : Nat) (bound : n ≤ 18) :
    Replay base s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := copied s n
    have path := ih (by omega)
    have p := proved n (by omega)
    have atLoop : mid.pc = base + 368#64 := by
      rw [p.pc,if_neg (by omega : n ≠ 18),pc]
    have allowed := rights n (by omega)
    have read : (Access.read (mid.reg 12) .double).permitted mid.mem = true := by
      rw [p.source]
      exact path.granted _ allowed.1
    have write : (Access.write (mid.reg 13) .double).permitted mid.mem = true := by
      rw [p.target]
      exact path.granted _ allowed.2
    obtain ⟨image,entry⟩ := path.keeps_code code executable
    have step := fragment_replay shift_sites.2 atLoop image entry (copy_grants mid read write)
    exact path.append step


theorem move_path (s : CPU) (base : Addr)
    (image : CodeLoadedAt base s) (code : CodeGrants riscvInstructions base s)
    (pc : s.pc = base+362#64)
    (rights : ∀ i < 18,
      (Access.read (s.reg 2 + 144#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 2 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (proof : ∀ i ≤ 18, Copied (moving s) (copied (moving s) i) i) :
    Replay base s (moveTrace s) (moved s) := by
  obtain ⟨src,dst,_,_,_,_,_,mem,site⟩ := vector_start s
  have start := fragment_replay shift_sites.1 pc image code (by exact ⟨rfl,rfl,rfl,trivial⟩)
  obtain ⟨ci,ce⟩ := start.keeps_code image code
  have atLoop : (moving s).pc = base + 368#64 := by rw [moving,site,pc,BitVec.add_assoc];rfl
  exact start.append (transfer_path base (moving s) ci ce atLoop
    (by unfold moving;rw [src,dst,mem];exact rights) proof 18 le_rfl)

theorem move_public (s t : CPU)
    (a : ∀ i ≤ 18, Copied (moving s) (copied (moving s) i) i)
    (b : ∀ i ≤ 18, Copied (moving t) (copied (moving t) i) i)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    moveTrace s = moveTrace t ∧ (moveTrace s).length = 93 := by
  obtain ⟨xs,xd,_,_,_,_,_,_,xp⟩ := vector_start s
  obtain ⟨ys,yd,_,_,_,_,_,_,yp⟩ := vector_start t
  obtain ⟨eq,len⟩ := transfer_public _ _ a b (by rw [moving,moving,xp,yp,pc])
    (by rw [moving,moving,xs,ys,sp]) (by rw [moving,moving,xd,yd,sp]) 18 le_rfl
  unfold moveTrace
  rw [List.length_append,len,eq]
  have obs (x : CPU) : observations copyStart x =
      [[.fetch x.pc 2],[.fetch (x.pc+2#64) 2],[.fetch (x.pc+2#64+2#64) 2]] := rfl
  rw [obs,obs,pc]
  exact ⟨rfl,rfl⟩

#print axioms shift_sites
#print axioms transfer_path
#print axioms move_path
#print axioms move_public

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift
