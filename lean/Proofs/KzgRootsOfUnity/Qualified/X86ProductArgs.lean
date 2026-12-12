import Proofs.KzgRootsOfUnity.Qualified.X86Product
import Proofs.KzgRootsOfUnity.Qualified.ARMLoopControl

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (shift_position previous_address)

def loopProduct (s : Cpu) := calledProduct (afterGuard s)

structure ProductArgs (base : Val) (s t : Cpu) (i : Nat) : Prop where
  pc : t.rip = multiplyBase base
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 0xc1#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  dest : t.regs.get .rdx = (element (s.regs.get .rbx) i).base
  previous : t.regs.get .rdi = (element (s.regs.get .rbx) (i - 1)).base
  root : t.regs.get .rsi = s.regs.get .rsp + 32#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0xc1#64)
  live : t.ms = none
  kept : ∀ r ∈ ([.rbx, .rbp, .r12] : List GPR), t.regs.get r = s.regs.get r

theorem product_args {base : Val} {s : Cpu} {i order : Nat}
    (pc : s.rip = base + 0xa4#64) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i) (size : s.regs.get .rbp = BitVec.ofNat 64 order)
    (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32)
    (exitCanonical : canonical (base + 0xc7#64) = true) (mulCanonical : canonical (multiplyBase base) = true) :
    ProductArgs base s (loopProduct s) i := by
  have tested := guard_pc pc live index size more.le fits exitCanonical
  rw [if_pos more] at tested
  have exitPlace : s.rip + 35#64 = base + 0xc7#64 := by rw [pc, BitVec.add_assoc]; rfl
  have guardFacts := guard_effect s live (exitPlace.symm ▸ exitCanonical)
  have held : (afterGuard s).regs = s.regs := guardFacts.2.1
  have unchanged : (afterGuard s).mem = s.mem := guardFacts.2.2.1
  have active : (afterGuard s).ms = none := guardFacts.2.2.2
  have call := call_product_effect tested active mulCanonical
  have ⟨regs, _, _, isLive⟩ := loop_args (afterGuard s) active
  have dest : ((afterGuard s).regs.get .r12 <<< (5 : Nat)) + (afterGuard s).regs.get .rbx =
      (element (s.regs.get .rbx) i).base := by
    rw [held, index, shift_position (more.le.trans fits)]
    change _ = s.regs.get .rbx + BitVec.ofNat 64 (32 * i)
    rw [BitVec.add_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold loopProduct
  all_goals rw [call]
  all_goals dsimp only
  · simp only [held, unchanged, Regs.get_set_same, Crypto.X86_64.read64_write64]
  · rw [Regs.get_set_same, held]
  · simpa (config := {decide := true}) [regs, Regs.get_set_ne] using dest
  · simp (config := {decide := true}) [regs, dest, Regs.get_set_ne]
    exact previous_address (s.regs.get .rbx) positive
  · simp (config := {decide := true}) [regs, held, Regs.get_set_ne]
  · rw [held, unchanged]
  · exact isLive
  · intro r known
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl <;>
      simp (config := {decide := true}) [regs, held, Regs.get_set_ne]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
