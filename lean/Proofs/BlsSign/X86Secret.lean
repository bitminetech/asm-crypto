import Proofs.BlsSkToPk.X86Secret
import Proofs.BlsSign.Scalar
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

namespace Crypto.BlsSign.X86_64

open Crypto.BlsSecretKey.X86_64 (path serial validKey)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrSub (modulusWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsSecretKey.X86_64 (poolWords HoldsReturn)

open Crypto.BlsSkToPk (accepted accepted_iff accepted_status status parsed)
open Crypto.BlsSkToPk.X86_64 (key secretOut)

theorem secret_effect (s : Cpu) (live : s.ms = none) (literal : poolWords s s.rip = modulusWords)
    (target : canonical (s.rip + 0x69#64) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) (borrowed : HoldsReturn s) :
    let t := secretOut s
    t.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ t.regs.get .rax = BlsSkToPk.status (key s) ∧
    t.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ t.ms = none ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    byteView t.mem = BlsSkToPk.parsed (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) := by
  have res := serial s live literal target ret borrowed (accepted (key s)) (accepted_iff _)
  exact ⟨res.returns,res.status.trans (accepted_status _).symm,res.stack,res.live,
    res.registers _ (by decide),res.registers _ (by decide),res.registers _ (by decide),res.memory⟩

#print axioms secret_effect

end Crypto.BlsSign.X86_64
