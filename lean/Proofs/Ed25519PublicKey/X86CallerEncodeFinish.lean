import Proofs.Ed25519PublicKey.X86EncodeOutputPublicTrace
import Proofs.Ed25519PublicKey.X86EncodeFinish
import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.Ed25519PublicKey.X86CallerFieldAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run restored_live)
open Crypto.X86_64.FieldReplay (loaded)

private theorem finishLive (s : Cpu) (live : s.ms = none) : (run encodeFinishCode s).ms = none := by
  let afterSign := signStored s
  have sign := signStored_effect s live
  let first := run (stackCopyWord 64 0) afterSign
  let second := run (stackCopyWord 64 1) first
  have a := stackCopyWord_effect afterSign 64 0 sign.live
  have b := stackCopyWord_effect first 64 1 a.live
  have c := stackCopyWord_effect second 64 2 b.live
  exact c.live

structure EncodeOutputMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded encodeImage base s
  code : CodeAuthority encodeImage base auth
  pc : s.rip = base + 102#64
  live : s.ms = none
  input : FieldReadBytes auth (s.regs.get .rsp) 96
  output : FieldWriteBytes auth (s.regs.get .rbx) 32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem callerEncoderOutput_fromMemory {base auth s} (entry : EncodeOutputMemory base auth s) :
    EncodeAccess base auth s encodeFinishCode := by
  have grants : observedDataGrants auth encodeFinishCode s := by
    apply fragmentDataGrants_fromObservations
    · intro instr member u
      have shape : encodeFinishCode = [
          ⟨.mov .q (.reg .rcx) (atBase .rsp 32), 5⟩,
          ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩,
          ⟨.mov .q (.reg .rax) (atBase .rsp 88), 5⟩,
          ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩,
          ⟨.mov .q (atBase .rbx 24) (.reg .rax), 4⟩,
          ⟨.mov .q (.reg .rax) (atBase .rsp 64), 5⟩, ⟨.mov .q (atBase .rbx 0) (.reg .rax), 3⟩,
          ⟨.mov .q (.reg .rax) (atBase .rsp 72), 5⟩, ⟨.mov .q (atBase .rbx 8) (.reg .rax), 4⟩,
          ⟨.mov .q (.reg .rax) (atBase .rsp 80), 5⟩, ⟨.mov .q (atBase .rbx 16) (.reg .rax), 4⟩] := rfl
      simp only [shape, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event seen a member p region
      have hits : a ∈ (blockObservation encodeFinishCode s).flatMap (fun event => event.2.2) :=
        List.mem_flatMap.mpr ⟨event, seen, member⟩
      rw [finish_observed s entry.live] at hits
      simp only [finishEvents, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.mem_nil_iff, or_false] at hits
      obtain ⟨j, fit, eq⟩ := region
      subst p
      rcases hits with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals change j < 8 at fit
      all_goals simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
      · exact entry.input (32 + j) (by omega)
      · exact entry.input (88 + j) (by omega)
      · exact entry.output (24 + j) (by omega)
      · exact entry.input (64 + j) (by omega)
      · exact entry.output j (by omega)
      · exact entry.input (72 + j) (by omega)
      · exact entry.output (8 + j) (by omega)
      · exact entry.input (80 + j) (by omega)
      · exact entry.output (16 + j) (by omega)
  exact fragmentPlacement_fromText (off := 102) (by decide +kernel)
    entry.pc entry.text entry.code grants (finishLive s entry.live)

structure EncodeRestoreMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded encodeImage base s
  code : CodeAuthority encodeImage base auth
  pc : s.rip = base + 149#64
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true
  stack : FieldReadBytes auth (s.regs.get .rsp + 104#64) 56

set_option maxRecDepth 8192 in
theorem callerEncoderRestore_fromMemory {base auth s} (input : EncodeRestoreMemory base auth s) :
    EncodeAccess base auth s encodeRestore := by
  have grants : observedDataGrants auth encodeRestore s := by
    change observedDataGrants auth (returnCode 104#64 4) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 104#64 4 input.live]
    apply popAccesses (s := releaseFrame s 104#64 4) returnSlots input.live
      (by
        intro slot h
        simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 104#64 4).regs.get .rsp = s.regs.get .rsp + 104#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact input.stack j fit
  have done : (run encodeRestore s).ms = none :=
    (congrArg Cpu.ms (return_run s 104#64 4 input.live input.link)).trans
      ((restored_live s 104#64 4).trans input.live)
  exact fragmentPlacement_fromText (off := 149) (by decide +kernel) input.pc input.text input.code grants done

end Crypto.Ed25519.PublicKey.X86_64
