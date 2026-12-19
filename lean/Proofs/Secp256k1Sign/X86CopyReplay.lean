import Proofs.Secp256k1Sign.X86CopyLoop
import Proofs.Secp256k1Sign.X86Grants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open ECDH.X86_64 (DataGrants parentTrace)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events DataPermitted)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline (Authority)
open Copy (dest source offset)

set_option maxRecDepth 55000
set_option maxHeartbeats 12000000

theorem copy_checked (os) : checkFragment os 0x784 copyCode = true := by
  cases os <;> decide +kernel

set_option maxHeartbeats 3000000

structure CopyAccess (a : Authority) (s : Cpu) : Prop where
  saved : ∀ i < 8, DataPermitted a ⟨false,dest (s.regs.get .rsp) i,8⟩
  candidate : ∀ i < 8, DataPermitted a ⟨false,source (s.regs.get .rsp) i,8⟩
  store : ∀ i < 8, DataPermitted a ⟨true,dest (s.regs.get .rsp) i,8⟩

theorem copy_data (s : Cpu) (i : Nat) (cursor : s.regs.get .rcx = offset i) (live : s.ms = none) :
    dataEvents copyCode s = some [⟨false,dest (s.regs.get .rsp) i,8⟩,
      ⟨false,source (s.regs.get .rsp) i,8⟩,⟨true,dest (s.regs.get .rsp) i,8⟩] := by
  simp (config := {decide := true}) [copyCode,copyBody,copyCount,copyJump,dataEvents,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    BitVec.add_assoc,cursor,indexed,Ea.addr,Ea.offset,Regs.get_set_ne,Cpu.writeMem,Scale.toVal,
    dest,source,BitVec.add_comm (offset i)]

theorem copy_replay {os base a s} {b : Bool} (h : CopyReady s b)
    (code : BoundCode os base a s) (pc : s.rip = base + 0x784#64) (access : CopyAccess a s)
    (n : Nat) (hn : n ≤ 8) :
    LinkedReplay (family os base) a s (copyEvents s n) (copyState s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have bound : n < 8 := by omega
    have path := ih (by omega)
    have prev := copy_prefix s b h n (by omega)
    have atPC : (copyState s n).rip = base + 0x784#64 := by
      rw [prev.pc, if_pos bound, BitVec.add_zero, pc]
    have grants : DataGrants a copyCode (copyState s n) := by
      apply DataGrants.of_legacy (by decide +kernel)
      apply data_grants_of_events (copy_data _ _ prev.cursor prev.live)
      rw [prev.stack]
      intro event belongs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
      rcases belongs with rfl | rfl | rfl
      · exact access.saved _ bound
      · exact access.candidate _ bound
      · exact access.store _ bound
    have image := path.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
    have step := fragment_replay (copy_checked os) atPC image code.rights grants
      (copy_prefix s b h (n+1) hn).live
    exact path.append step

end Crypto.Secp256k1.Sign.X86_64
