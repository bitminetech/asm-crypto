import Proofs.Ed25519PublicKey.X86ReboundPointTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority move_effect move)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64 (direct_call store64_outside)
open Crypto.ARM64.Imported (address_delta write64_cells_outside caller_region_contains_offset)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem reboundEncoderArgs_keeps (s : Cpu) (live : s.ms = none) :
    let out := run publicKeyEncodeArgs s
    out.mem = s.mem ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.rip = s.rip + 8#64 ∧ out.ms = none := by
  let a := step (move .rdi .rbx) s
  have moved := move_effect s .rdi .rbx live
  have ready : a.ms = none := (congrArg Cpu.ms moved).trans live
  change let out := step ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩ a
    out.mem = _ ∧ out.regs.get .rsp = _ ∧ out.rip = _ ∧ out.ms = _
  rw [step_lea .q .rsi _ ready rfl, show a = _ from moved]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc, live]

private theorem fieldAt_callPush (s : Cpu) (sp link : Val) (offset : Nat) (small : offset ≤ 160) :
    fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + BitVec.ofNat 64 offset) =
      fieldAt s (sp + 64#64 + BitVec.ofNat 64 offset) := by
  let dst := sp + 64#64 + BitVec.ofNat 64 offset
  let pushed := s.mem.writeSize .q (sp - 8#64) link
  have word (off : Nat) (fits : off ≤ 24) :
      pushed.readSize .q (dst + BitVec.ofNat 64 off) = s.mem.readSize .q (dst + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64, show byteView pushed = _ from byteView_write64 (m := s.mem) _ _]
    apply read64_eq_of_cells
    intro j
    apply write64_cells_outside
    have base : sp + 64#64 = sp - 8#64 + 72#64 := by
      rw [show 72#64 = 8#64 + 64#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    dsimp only [dst]
    rw [base, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    omega
  have zero : pushed.readSize .q dst = s.mem.readSize .q dst := by simpa using word 0 (by decide)
  have one : pushed.readSize .q (dst + 8) = s.mem.readSize .q (dst + 8) := word 8 (by decide)
  have two : pushed.readSize .q (dst + 16) = s.mem.readSize .q (dst + 16) := word 16 (by decide)
  have three : pushed.readSize .q (dst + 24) = s.mem.readSize .q (dst + 24) := word 24 (by decide)
  unfold fieldAt memoryWords
  change (Crypto.X25519.Add.Words.mk (pushed.readSize .q dst) (pushed.readSize .q (dst + 8))
    (pushed.readSize .q (dst + 16)) (pushed.readSize .q (dst + 24))).bytes = _
  rw [zero, one, two, three]

private theorem pointAt_callPush (s : Cpu) (sp link : Val) :
    pointAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64) = pointAt s (sp + 64#64) := by
  have x := fieldAt_callPush s sp link 0 (by decide)
  change fieldAt _ (sp + 64#64 + 0#64) = fieldAt _ (sp + 64#64 + 0#64) at x
  rw [BitVec.add_zero] at x
  have y : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 32) =
      fieldAt s (sp + 64#64 + 32) := fieldAt_callPush s sp link 32 (by decide)
  have z : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 64) =
      fieldAt s (sp + 64#64 + 64) := fieldAt_callPush s sp link 64 (by decide)
  have t : fieldAt {s with mem := s.mem.writeSize .q (sp - 8#64) link} (sp + 64#64 + 96) =
      fieldAt s (sp + 64#64 + 96) := fieldAt_callPush s sp link 96 (by decide)
  simp only [pointAt, x, y, z, t]


private theorem linkedPointInput (entry parent : Cpu) (link addr : Val)
    (source : entry.regs.get .rsi = parent.regs.get .rsp + 64#64)
    (memory : entry.mem = parent.mem.writeSize .q (parent.regs.get .rsp - 8#64) link)
    (address : addr = parent.regs.get .rsp + 64#64) :
    encodingPoint entry = pointAt parent addr := by
  have memOnly (t u : Cpu) (p : Val) (same : t.mem = u.mem) : pointAt t p = pointAt u p := by
    unfold pointAt fieldAt memoryWords
    rw [same]
  change pointAt entry (entry.regs.get .rsi) = pointAt parent addr
  rw [source, address]
  exact (memOnly _ _ _ memory).trans (pointAt_callPush parent _ _)

set_option maxRecDepth 8192 in
theorem reboundEncoder_callMemory {base : Val} {auth : Crypto.Baseline.Authority} {parent called : Cpu}
    (shape : called = step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent))
    (priorPC : parent.rip = base + 53#64)
    (priorLive : parent.ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    called.mem = parent.mem.writeSize .q (parent.regs.get .rsp - 8#64) ((run publicKeyEncodeArgs parent).rip + 5#64) := by
  let args := run publicKeyEncodeArgs parent
  have view := reboundEncoderArgs_keeps parent priorLive
  have target : args.rip + 5#64 + reboundEncodeDisplacement = base + 4688#64 := by
    rw [show args.rip = _ from view.2.2.1, priorPC, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (args.rip + 5#64 + reboundEncodeDisplacement) = true := by
    rw [target]
    simpa only [BitVec.add_zero] using (code.code 0 (by decide +kernel)).1
  rw [shape, show step (seedCall reboundEncodeDisplacement) args = _ from
      direct_call args reboundEncodeDisplacement view.2.2.2 canonicalTarget]
  change args.mem.writeSize .q (args.regs.get .rsp - 8#64) (args.rip + 5#64) = _
  rw [show args.mem = _ from view.1, show args.regs.get .rsp = _ from view.2.1]

set_option maxRecDepth 8192 in
theorem reboundEncoder_source {base : Val} {auth : Crypto.Baseline.Authority} {root parent called : Cpu}
    (shape : called = step (seedCall reboundEncodeDisplacement) (run publicKeyEncodeArgs parent))
    (source : called.regs.get .rsi = root.regs.get .rsp - 184#64)
    (priorPC : parent.rip = base + 53#64)
    (priorSP : parent.regs.get .rsp = root.regs.get .rsp - 248#64)
    (priorLive : parent.ms = none)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    encodingPoint called = pointAt parent (root.regs.get .rsp - 184#64) := by
  let args := run publicKeyEncodeArgs parent
  have physical := reboundEncoder_callMemory shape priorPC priorLive code
  have point : root.regs.get .rsp - 184#64 = parent.regs.get .rsp + 64#64 := by
    rw [priorSP]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact linkedPointInput called parent (args.rip + 5#64) (root.regs.get .rsp - 184#64)
    (source.trans point) physical point

end Crypto.Ed25519.PublicKey.X86_64.Rebound
