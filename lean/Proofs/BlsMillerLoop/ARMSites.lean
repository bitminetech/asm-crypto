import Proofs.BlsMillerLoop.ARMCopyReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

def copySite (sq add : Bool) : Nat := if sq then 424 else if add then 580 else 488
def copyEnd (sq add : Bool) : Nat := if sq then 448 else if add then 608 else 516

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.BlsFp12CyclotomicPow.ARM64 (again)

theorem copy_checks (sq add : Bool) :
    let atSite := copySite sq add
    checkStraightLine program atSite (copyStart sq) = true ∧
    checkStraightLine program (atSite+skipBytes sq) (copyBody sq) = true ∧
    decodeAt program (atSite+skipBytes sq+16) = some again ∧ atSite+skipBytes sq+16 < 2^64 := by
  cases sq <;> cases add <;> decide +kernel

attribute [local irreducible] moving

theorem transfer {base : Word} {s : Arm64.State} {b : Buffers} (sq add : Bool)
    (v : b.Valid) (a : Pointers b s) (live : s.status = .Running)
    (load : (program base).CodeLoaded s.mem)
    (pc : s.pc = base + BitVec.ofNat 64 (copySite sq add))
    (read : ∀ i : Fin 72, s.mem.canRead (b.src sq + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (write : ∀ i : Fin 72, s.mem.canWrite (b.f + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := moving sq s 72
    Path base s (transferTrace b sq s.pc s.sp 72) t ∧ CopyBack b (b.src sq) s.mem t.mem ∧
      Carried s t ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.pc = base + BitVec.ofNat 64 (copyEnd sq add) := by
  obtain ⟨p,q,r,fits⟩ := copy_checks sq add
  have path := transfer_replay sq v a live load pc p q r fits read write 72 (by decide)
  obtain ⟨effect,regs,sp,status,next⟩ := copied v a sq read write
  refine ⟨path,effect,regs,sp,status.trans live,?_⟩
  rw [next,pc,BitVec.add_assoc]
  cases sq <;> cases add <;> rfl

#print axioms copy_checks
#print axioms transfer

end Crypto.BlsMillerLoop.ARM64
