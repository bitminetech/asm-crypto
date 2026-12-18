import Proofs.BlsMillerDouble.X86Code
import Proofs.BlsMiller.X86Return

set_option autoImplicit false
namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller.X86_64 (Returned restore)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)

theorem return_effect (entry s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = (locations entry).work)
    (link : s.mem.readSize .q (entry.regs.get .rsp) = entry.mem.readSize .q (entry.regs.get .rsp))
    (target : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true)
    (words : ∀ i : Fin 6, s.mem.readSize .q
      (entry.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = entry.regs.get (savedReg i)) :
    Returned entry s (execute release s) := by
  apply restore entry s 776 live _ link target words
  rw [stack]
  change entry.regs.get .rsp - 824#64 + 776#64 = entry.regs.get .rsp - 48#64
  bv_omega

#print axioms return_effect

end Crypto.BlsMillerDouble.X86_64
