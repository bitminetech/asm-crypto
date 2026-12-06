import Proofs.Ed25519PublicKey.X86CallerSHAUpdatedSeed

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (store64_outside frame_saved_memory frame_saved_outside savedBase)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)

private theorem finalArgs_keepsMemory (s : Cpu) (live : s.ms = none) :
    (run finalArgs s).mem = s.mem := by
  simp (config := {decide := true}) [finalArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem wrapperAccess_live {base auth s i code} (placed : WrapperAccess base auth s (i :: code)) :
    s.ms = none := by
  cases placed with
  | next first rest => exact first.live

set_option maxRecDepth 8192 in
private theorem finalCall_memory {base auth s} (dispatch : SeedWrapperFinalDispatch base auth s) :
    ∃ value, (wrapperFinalEntry s).mem =
      (wrapperUpdated s).mem.writeSize .q (s.regs.get .rsp - 272#64) value := by
  let ready := wrapperFinalSite s
  have detail := call_operands ready 347#64 dispatch.call.live dispatch.call.canonical
  have dst : ready.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 :=
    detail.2.2.2.2.1.symm.trans dispatch.stack
  have liveBefore : (wrapperUpdated s).ms = none := wrapperAccess_live dispatch.prepare
  have memory : ready.mem = (wrapperUpdated s).mem := finalArgs_keepsMemory _ liveBefore
  refine ⟨ready.rip + 5#64, ?_⟩
  rw [show (wrapperFinalEntry s).mem = _ from detail.2.2.2.2.2, memory, dst]

structure SeedFinalCallerSeed (s : Cpu) (seed : Vector UInt8 32) : Prop where
  count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = 32#64
  copied : ∀ i : Fin 32, s.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

private theorem savedDistance (base : Val) (j gap : Nat) (fits : gap + j < 2^64) :
    ((base + BitVec.ofNat 64 j) - (base - BitVec.ofNat 64 gap)).toNat = gap + j :=
  frameDistance base j gap fits

set_option maxRecDepth 8192 in
theorem seedWrapper_finalSeed {base auth s seed} (dispatch : SeedWrapperFinalDispatch base auth s)
    (data : WrapperUpdatedSeed s seed) : SeedFinalCallerSeed (wrapperFinalEntry s) seed := by
  let final := wrapperFinalEntry s
  let sp := s.regs.get .rsp
  obtain ⟨link, memory⟩ := finalCall_memory dispatch
  have countAddr : final.regs.get .rdi + 64#64 = sp - 200#64 := by
    rw [dispatch.ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bufferAddr : final.regs.get .rdi + 72#64 = sp - 192#64 := by
    rw [dispatch.ctx]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have countGap : sp - 272#64 = (sp - 200#64) - 72#64 := by rw [BitVec.sub_sub]; rfl
  have bufferGap : sp - 272#64 = (sp - 192#64) - 80#64 := by rw [BitVec.sub_sub]; rfl
  refine ⟨?_, ?_⟩
  · rw [countAddr, ← data.count]
    apply Mem.readN_congr
    intro j fit
    rw [show final.mem = _ from memory]
    apply store64_outside
    change j < 8 at fit
    rw [countGap, savedDistance (sp - 200#64) j 72 (by omega)]
    omega
  · intro i
    rw [bufferAddr, show final.mem = _ from memory]
    rw [store64_outside _ _ _ _ (by
      change 8 ≤ (sp - 192#64 + BitVec.ofNat 64 i.val - (sp - 272#64)).toNat
      rw [bufferGap, savedDistance (sp - 192#64) i.val 80 (by have := i.isLt; omega)]
      omega)]
    exact data.bytes i

set_option maxRecDepth 8192 in
theorem finalSaved_seed {s : Cpu} {seed : Vector UInt8 32} (live : s.ms = none)
    (context : s.regs.get .rdi = s.regs.get .rsp + 8#64) (data : SeedFinalCallerSeed s seed) :
    SeedFinalCallerSeed (finalSaved s) seed := by
  let saved := finalSaved s
  have steps := caller_enter_execution s 8#64 4 live
  have view := entered_caller_state s 8#64 4
  have ctx : saved.regs.get .rdi = s.regs.get .rdi := by
    rw [show saved = _ from steps, view.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have keep (p : Val) (near : 48 ≤ (p - savedBase s).toNat) : saved.mem.read p = s.mem.read p := by
    rw [show saved = _ from steps, view.2.2.2, ← frame_saved_memory .entry s]
    exact frame_saved_outside .entry s p near
  have addressGap (offset : Nat) (small : offset < 128) :
      48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 offset - savedBase s).toNat := by
    rw [savedBase, savedDistance _ offset 48 (by omega)]
    omega
  refine ⟨?_, ?_⟩
  · rw [ctx, ← data.count]
    apply Mem.readN_congr
    intro j fit
    apply keep
    rw [context, BitVec.add_assoc (s.regs.get .rsp) 8#64 64#64, BitVec.add_assoc,
      ← show BitVec.ofNat 64 72 = 8#64 + 64#64 from rfl,
      ← BitVec.ofNat_add]
    exact addressGap (72 + j) (by change j < 8 at fit; omega)
  · intro i
    rw [ctx, ← data.copied i]
    apply keep
    rw [context, BitVec.add_assoc (s.regs.get .rsp) 8#64 72#64, BitVec.add_assoc,
      ← show BitVec.ofNat 64 80 = 8#64 + 72#64 from rfl,
      ← BitVec.ofNat_add]
    exact addressGap (80 + i.val) (by have := i.isLt; omega)

end Crypto.Ed25519.PublicKey.X86_64
