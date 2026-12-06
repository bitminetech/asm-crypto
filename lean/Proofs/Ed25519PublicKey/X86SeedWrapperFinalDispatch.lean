import Proofs.Ed25519PublicKey.X86SeedUpdateReturnedView

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (direct_call)
open Crypto.Poly1305.X86_64 (CodeAuthority)

structure SeedWrapperFinalDispatch (base : Val) (auth : Authority) (s : Cpu) : Prop where
  prepare : WrapperAccess base auth (wrapperUpdated s) finalArgs
  call : SeedCallPlacement wrapperImage base auth (wrapperFinalSite s) 48 347#64
  pc : (wrapperFinalEntry s).rip = base + 400#64
  live : (wrapperFinalEntry s).ms = none
  stack : (wrapperFinalEntry s).regs.get .rsp = s.regs.get .rsp - 272#64
  ctx : (wrapperFinalEntry s).regs.get .rdi = s.regs.get .rsp - 264#64
  output : (wrapperFinalEntry s).regs.get .rsi = (wrapperUpdated s).regs.get .rbp

private theorem finalMoves_effect (s : Cpu) (live : s.ms = none) :
    let out := run finalArgs s
    out.rip = s.rip + 6#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rsp ∧ out.regs.get .rsi = s.regs.get .rbp := by
  simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem finalMoves_memory (s : Cpu) (live : s.ms = none) :
    (run finalArgs s).mem = s.mem := by
  simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same]

theorem seedWrapper_finalEntryMemory {base auth s} (dispatch : SeedWrapperFinalDispatch base auth s)
    (live : (wrapperUpdated s).ms = none) :
    (wrapperFinalEntry s).mem = (wrapperUpdated s).mem.writeSize .q
      ((wrapperFinalEntry s).regs.get .rsp) (base + 53#64) := by
  have go := call_operands (wrapperFinalSite s) 347#64 dispatch.call.live dispatch.call.canonical
  have pc := dispatch.call.site
  rw [show (wrapperFinalEntry s).mem = _ from go.2.2.2.2.2,
    show (wrapperFinalEntry s).regs.get .rsp = _ from go.2.2.2.2.1,
    show (wrapperFinalSite s).mem = _ from finalMoves_memory (wrapperUpdated s) live,
    pc, BitVec.add_assoc]
  rfl

attribute [local irreducible] updateCopied updateCopyStart seedCopyPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem seedWrapper_finalDispatch {base auth s} (c : SeedWrapperInitMemory base auth s)
    (entry : WrapperUpdateEntryView base s)
    (returned : SeedUpdateReturnedView (wrapperUpdateEntry s) (base + 42#64))
    (text : loaded wrapperImage base (wrapperUpdated s))
    (target : canonical (base + 400#64) = true) :
    SeedWrapperFinalDispatch base auth s := by
  let before := wrapperUpdated s
  let ready := wrapperFinalSite s
  let final := wrapperFinalEntry s
  have args := finalMoves_effect before returned.live
  have access : WrapperAccess base auth before finalArgs :=
    fragmentPlacement_fromText (off := 42) (by decide +kernel) returned.pc text c.wrapperCode
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ args.2.1
  have pc : ready.rip = base + 48#64 := by
    rw [show ready.rip = _ from args.1, show before.rip = _ from returned.pc, BitVec.add_assoc]
    rfl
  have frame : before.regs.get .rsp = s.regs.get .rsp - 264#64 := by
    rw [show before.regs.get .rsp = _ from returned.sp, entry.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stack : ready.regs.get .rsp = s.regs.get .rsp - 264#64 := args.2.2.1.trans frame
  have live : ready.ms = none := args.2.1
  have landing : ready.rip + 5#64 + 347#64 = base + 400#64 := by
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have call : SeedCallPlacement wrapperImage base auth ready 48 347#64 := by
    refine ⟨pc, fragment_keepsText access c.wrapperCode text, live, ⟨?_, ?_⟩, landing.symm ▸ target⟩
    · rintro _ ⟨j, fit, rfl⟩
      change j < 5 at fit
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.wrapperCode.code (48 + j) (by
        have extent : 53 ≤ Crypto.Keccak256.byteLength wrapperImage := by decide +kernel
        omega)
    · intro a hit _ ⟨j, fit, eq⟩
      rw [seedCallAccess, List.mem_singleton] at hit
      subst a
      subst_vars
      change j < 8 at fit
      change canonical (ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ auth.writable _
      rw [stack, BitVec.sub_sub, show 264#64 + 8#64 = 272#64 from rfl]
      exact c.stack j (by omega)
  have effect := direct_call ready 347#64 live call.canonical
  have detail := call_operands ready 347#64 live call.canonical
  refine ⟨access, call, ?_, ?_, ?_, detail.1.trans (args.2.2.2.1.trans frame),
    detail.2.1.trans args.2.2.2.2⟩
  · change final.rip = _
    rw [show final = _ from effect]
    exact landing
  · change final.ms = none
    rw [show final = _ from effect]
    exact live
  · have output : final.regs.get .rsp = ready.regs.get .rsp - 8#64 := detail.2.2.2.2.1
    rw [output, stack, BitVec.sub_sub]
    rfl

end Crypto.Ed25519.PublicKey.X86_64
