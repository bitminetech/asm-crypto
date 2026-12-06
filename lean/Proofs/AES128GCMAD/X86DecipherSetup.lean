import Proofs.AES128GCMAD.X86CheckTag
import Proofs.AES128GCMAD.X86DecipherRegions

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect leaWord lea_word_effect)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack ctrMode ctr_mode_effect)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses ctrXorPC)

private theorem decipher_code : decipherArgs =
    [move .rdi .rsp, leaWord .rsi .rsp 800#64 8, move .rdx .rcx,
      leaWord .rcx .r14 24#64 4, move .r8 .r15, ctrMode] := by decide +kernel

structure DecipherArguments (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 27#64
  memory : out.mem = s.mem
  schedule : out.regs.get .rdi = s.regs.get .rsp
  counter : out.regs.get .rsi = s.regs.get .rsp + 800#64
  input : out.regs.get .rdx = s.regs.get .rcx
  output : out.regs.get .rcx = s.regs.get .r14 + 24#64
  count : out.regs.get .r8 = s.regs.get .r15
  mode : out.regs.get .r9 = 1#64
  kept : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 →
    out.regs.get r = s.regs.get r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3400000 in
theorem decipher_arguments (s : Cpu) (live : s.ms = none) : DecipherArguments s (execute decipherArgs s) := by
  rw [decipher_code]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [move_effect, lea_word_effect, ctr_mode_effect, live,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r a b c d e f
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ c.symm,
    Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ e.symm, Regs.get_set_ne _ _ _ _ f.symm]

private theorem decipher_grants (authority : Authority) (s : Cpu) : DataGrants authority decipherArgs s := by
  rw [decipher_code]
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem decipher_trace (s : Cpu) (live : s.ms = none) :
    observations decipherArgs s = staticEvents s.rip decipherArgs [[], [], [], [], [], []] := by
  have copy (u : Cpu) (a b : GPR) : ctrAccesses u (move a b) = some [] := rfl
  have addr (u : Cpu) (a b : GPR) (off : Val) (len : Nat) : ctrAccesses u (leaWord a b off len) = some [] := rfl
  have mode (u : Cpu) : ctrAccesses u ctrMode = some [] := rfl
  rw [decipher_code]
  simp (config := {decide := true}) only [observations, copy, addr, mode, Option.getD_some, move_effect,
    lea_word_effect, live, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

def decipherSetupEvents (base workspace : Val) : List Event :=
  staticEvents (wrapperPC base 0x1ea) decipherArgs [[], [], [], [], [], []] ++
    [(wrapperPC base 0x205, CallSite.decipher.instruction, [⟨true, workspace - 8#64, 8⟩])]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4000000 in
theorem place_decipher {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (tag : AfterTag call s) (ok : matched call) :
    let child := step CallSite.decipher.instruction (execute decipherArgs s)
    LinkedReplay (family base) call.authority s (decipherSetupEvents base (wrapperStack call.cpu)) child ∧
      PlacedDecipher call child ∧ child.mem = s.mem.writeSize .q (wrapperStack call.cpu - 8#64) (wrapperPC base 0x20a) := by
  let p := execute decipherArgs s
  let child := step CallSite.decipher.instruction p
  have placement := decipher_arguments s tag.state.live
  have rsp : p.regs.get .rsp = wrapperStack call.cpu :=
    (placement.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans tag.state.stack
  have body : s.rip = wrapperPC base 0x1ea := by simpa only [if_pos ok] using tag.pc
  have pc : p.rip = wrapperPC base CallSite.decipher.offset := by
    rw [show p.rip = _ from placement.pc, body, wrapper_pc_plus]
    rfl
  have args := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2.2.1 body
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (decipher_grants call.authority s) placement.live
  have target : wrapperPC base CallSite.decipher.target = ctrXorPC (aesBase base) 0 := by
    simp [wrapperPC, CallSite.target, ctrXorPC, aesBase, Crypto.AES128CTR.X86_64.ctrXorOffset, ctrOffset,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have valid : canonical (wrapperPC base CallSite.decipher.target) = true := by
    have location : wrapperPC base CallSite.decipher.target = (Image.cipher .xor).address base + BitVec.ofNat 64 0 := by
      simp [wrapperPC, CallSite.target, Image.address, aesBase, Crypto.AES128CTR.X86_64.CtrRoutine.address,
        Crypto.AES128CTR.X86_64.CtrRoutine.offset, Crypto.AES128CTR.X86_64.ctrXorOffset, ctrOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [location]
    exact (call.imagesAllowed (.cipher .xor)).code 0 (by decide +kernel) |>.1
  have native := CallSite.decipher.native pc ((call.images.kept call.imagesAllowed (start.append args)) .wrapper)
    (call.imagesAllowed .wrapper) placement.live valid (call_slot_write call rsp)
  have effect := CallSite.decipher.entered pc placement.live valid
  have get (r : GPR) (h : r ≠ .rsp) : child.regs.get r = p.regs.get r := by
    rw [show child = _ from effect, Regs.get_set_ne _ _ _ _ h.symm]
  have kept (r : GPR) (h : r ≠ .rsp) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rdx) (d : r ≠ .rcx)
      (e : r ≠ .r8) (f : r ≠ .r9) : child.regs.get r = s.regs.get r :=
    (get r h).trans (placement.kept r a b c d e f)
  have work : WorkRegisters call child := by
    constructor
    · apply tag.state.work.arguments.kept
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact kept _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · rw [kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact tag.state.work.count
  have source : p.regs.get .rdx = (ciphertextPayload call).base := by
    rw [show p.regs.get .rdx = _ from placement.input, tag.input]
    rfl
  have output : p.regs.get .rcx = (plaintextPayload call).base := by
    rw [show p.regs.get .rcx = _ from placement.output, tag.state.work.arguments.output]
    rfl
  have ready : PlacedDecipher call child := by
    refine ⟨(congrArg Cpu.rip effect).trans target, (congrArg Cpu.ms effect).trans placement.live,
      ?_, (get _ (by decide)).trans (placement.schedule.trans tag.state.stack),
      (get _ (by decide)).trans (placement.counter.trans (congrArg (· + 800#64) tag.state.stack)),
      (get _ (by decide)).trans source, (get _ (by decide)).trans output, ?_,
      (get _ (by decide)).trans placement.mode, ?_, work⟩
    · rw [show child = _ from effect, Regs.get_set_same, rsp]
    · rw [get .r8 (by decide), show p.regs.get .r8 = _ from placement.count, tag.state.work.count]
    · rw [show child = _ from effect, Regs.get_set_same, read64_write64]
      rfl
  have run := args.append native
  rw [decipher_trace s tag.state.live, body] at run
  refine ⟨?_, ready, ?_⟩
  · simpa only [decipherSetupEvents, CallSite.event, pc, rsp] using run
  · change child.mem = _
    rw [show child = _ from effect, show p.mem = _ from placement.memory, rsp]
    rfl

end Crypto.AES128GCMAD.X86_64
