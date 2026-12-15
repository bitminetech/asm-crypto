import Proofs.BlsSkToPk.X86Args
import Proofs.BlsSkToPk.Scalar
import Proofs.BlsSecretKey.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSkToPk.X86_64

open Crypto.BlsSecretKey.X86_64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsSecretKey.X86_64 (poolWords HoldsReturn)

def key (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rdi)
def secretOut (s : Cpu) := execute (path (accepted (key s))) s

theorem secret_effect (s : Cpu) (live : s.ms = none) (literal : poolWords s s.rip = modulusWords)
    (target : canonical (s.rip + 0x69#64) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (borrowed : HoldsReturn s) :
    let t := secretOut s
    t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ t.regs.get .rax = status (key s) ∧
    t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    byteView t.mem = parsed (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) := by
  have res := serial s live literal target ret borrowed (accepted (key s)) (accepted_iff _)
  exact ⟨res.returns,res.status.trans (accepted_status _).symm,res.stack,res.live,
    res.registers _ (by decide),res.memory⟩

end Crypto.BlsSkToPk.X86_64
