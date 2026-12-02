import Proofs.AES128CTR.X86CtrIterationReplay
import Proofs.AES128CTR.X86EncryptReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (CTRIncrement)

set_option maxRecDepth 8192 in
theorem ctr_cipher_native (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement)
    (entry : CtrCodeAuthority base a) (access : CtrEncryptCallAccess base (ctrStaged s mode))
    (perms : Encrypt4Permissions base a (ctrEncryptEntry (ctrStaged s mode))) :
    CtrIterationCipher base a s mode encrypt4Budget := by
  let staged := ctrStaged s mode
  let ready := ctrEncryptEntry staged
  intro live pc code
  have args := ctr_encrypt_entry_effect base staged live pc access.target
  have alive : ready.ms = none := (congrArg Cpu.ms args).trans live
  have atCipher : ready.rip = encryptPC base 0 := congrArg Cpu.rip args
  have back : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [show ready = _ from args]
    have stack : ((((staged.regs.set .rdi (staged.regs.get .rbx)).set .rsi (staged.regs.get .rsp)).set .rsp
        (staged.regs.get .rsp - 8#64))).get .rsp = staged.regs.get .rsp - 8#64 :=
      Regs.get_set_same _ _ _
    change canonical ((staged.mem.writeSize .q (staged.regs.get .rsp - 8#64) (ctrXorPC base 0x82)).readSize .q _) = true
    rw [stack, readSize_writeSize_q]
    exact access.resume
  exact encrypt4_observed base a ready alive atCipher access.leaf back perms code entry

end Crypto.AES128CTR.X86_64
