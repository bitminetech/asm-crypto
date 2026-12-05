import Proofs.KzgFrInverse.X86Finish
import Proofs.KzgFrInverse.X86OnePublic

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open EthLib.Cryptography.Bls (Fr)

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  input : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  output : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem SamePublic.slots {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    totalStack a.cpu = totalStack b.cpu := congrArg (fun p => Crypto.HMACSHA256.stackRegion p 232) same.stack

theorem SamePublic.accumulator {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (accumulatorSlot a.cpu).base = (accumulatorSlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 48 32).base) same.slots

theorem SamePublic.base_copy {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    (copySlot a.cpu).base = (copySlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 80 32).base) same.slots

theorem frame_public (slots : List (GPR × Nat)) {s t : Cpu} (frame : Val)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) s =
      publicEvents (slots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm frame), 4⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, _, ([] : List DataAccess))] = [(t.rip, _, [])]
    rw [pc]
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, call_push_step _ _ ls, call_push_step _ _ lt]
    have head : (s.rip, pushInstruction slot, (localAccesses s (pushInstruction slot)).getD []) =
        (t.rip, pushInstruction slot, (localAccesses t (pushInstruction slot)).getD []) := by
      change (s.rip, pushInstruction slot, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : DataAccess)]) = _
      change _ = (t.rip, pushInstruction slot, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : DataAccess)])
      rw [pc, sp]
    have r := ih (s := saveRegister s slot) (t := saveRegister t slot) ls lt
      (by simp only [saveRegister, pc]) (by simp only [saveRegister, Regs.get_set_same, sp])
    exact congrArg₂ List.cons head r

theorem inverse_prefix_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents inverseSetup a.cpu = publicEvents inverseSetup b.cpu := by
  have equal : publicEvents inverseFrame a.cpu = publicEvents inverseFrame b.cpu :=
    frame_public saveSlots 8 a.live b.live (a.pc.trans b.pc.symm) same.stack
  rw [inverseSetup, publicEvents_append, publicEvents_append, equal, frame_effect _ a.live, frame_effect _ b.live]
  have fpc : (framed a.cpu).rip = (framed b.cpu).rip := by rw [framed_pc, framed_pc, a.pc, b.pc]
  have stepPC : (step locateExponent (framed a.cpu)).rip = (step locateExponent (framed b.cpu)).rip := by
    rw [locate_effect _ a.live, locate_effect _ b.live, a.pc, b.pc]
  have stepStack : (step locateExponent (framed a.cpu)).regs.get .rsp - 8#64 =
      (step locateExponent (framed b.cpu)).regs.get .rsp - 8#64 := by
    rw [locate_effect _ a.live, locate_effect _ b.live,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsp),
      a.entry_stack_slots.2, b.entry_stack_slots.2, same.slots]
  have tail :
      publicEvents [locateExponent, callPower] (framed a.cpu) = publicEvents [locateExponent, callPower] (framed b.cpu) := by
    change [((framed a.cpu).rip, locateExponent, ([] : List DataAccess)),
      ((step locateExponent (framed a.cpu)).rip, callPower,
        [⟨true, (step locateExponent (framed a.cpu)).regs.get .rsp - 8#64, 8⟩])] =
      [((framed b.cpu).rip, locateExponent, []),
        ((step locateExponent (framed b.cpu)).rip, callPower,
          [⟨true, (step locateExponent (framed b.cpu)).regs.get .rsp - 8#64, 8⟩])]
    rw [fpc, stepPC, stepStack]
  exact congrArg _ tail

private theorem input_copy_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents basePrep (savedPowerFrame a.cpu) = publicEvents basePrep (savedPowerFrame b.cpu) := by
  have argS := a.setup_pointers
  have bs := b.setup_pointers
  have head : publicEvents copyInputCursors (savedPowerFrame a.cpu) = publicEvents copyInputCursors (savedPowerFrame b.cpu) := by
    apply pure_observe (pc := argS.framePC.trans bs.framePC.symm) (liveS := argS.copiesLive) (liveT := bs.copiesLive)
    · intro i hit s
      simp only [copyInputCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl <;> rfl
    · decide +kernel
  have tail : publicEvents copies (baseCopyInput a.cpu) = publicEvents copies (baseCopyInput b.cpu) := by
    rw [copy_trace _ _ argS.copiesLive, copy_trace _ _ bs.copiesLive, argS.copiesPC, bs.copiesPC, argS.src, bs.src, argS.dst, bs.dst,
      show (inputArea a.cpu).base = (inputArea b.cpu).base from same.input, same.base_copy]
  rw [basePrep, publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

private theorem one_ready {base : Val} (c : Invocation base) :
    (baseCopied c.cpu).rip = powerBase base + 0x54#64 ∧ (baseCopied c.cpu).ms = none := by
  have setup := c.setup_pointers
  have facts := copy_effect (baseCopyInput c.cpu) setup.copiesLive
  refine ⟨?_, facts.live⟩
  change (execute copies (baseCopyInput c.cpu)).rip = _
  rw [facts.pc, setup.copiesPC, BitVec.add_assoc]
  rfl

private theorem one_copy_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    publicEvents onePrep (baseCopied a.cpu) = publicEvents onePrep (baseCopied b.cpu) := by
  have argS := a.setup_pointers
  have bs := b.setup_pointers
  let addressOps : List Instr := [locateOne, setAccumulator]
  have pref : publicEvents addressOps (baseCopied a.cpu) = publicEvents addressOps (baseCopied b.cpu) := by
    apply pure_observe (pc := (one_ready a).1.trans (one_ready b).1.symm) (liveS := argS.oneLive) (liveT := bs.oneLive)
    · intro i hit s
      simp only [addressOps, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · decide +kernel
  have middle := copy_one_public argS.oneLive bs.oneLive (argS.onePC.trans bs.onePC.symm)
    (argS.oneSrc.trans bs.oneSrc.symm) (argS.oneDst.trans (same.accumulator.trans bs.oneDst.symm))
  have pcA : (oneCopied a.cpu).rip = powerBase base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput a.cpu)).rip = _
    rw [inserted_pc, argS.onePC, BitVec.add_assoc]
    rfl
  have pcB : (oneCopied b.cpu).rip = powerBase base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput b.cpu)).rip = _
    rw [inserted_pc, bs.onePC, BitVec.add_assoc]
    rfl
  have tail : publicEvents [setBitIndex] (oneCopied a.cpu) = publicEvents [setBitIndex] (oneCopied b.cpu) := by
    change [((oneCopied a.cpu).rip, setBitIndex, ([] : List DataAccess))] =
      [((oneCopied b.cpu).rip, setBitIndex, [])]
    rw [pcA, pcB]
  have observations {c : Invocation base} (live : (oneCopyInput c.cpu).ms = none) :
      publicEvents onePrep (baseCopied c.cpu) =
        (publicEvents addressOps (baseCopied c.cpu) ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
          publicEvents [setBitIndex] (oneCopied c.cpu) := by
    rw [onePrep, publicEvents_append, publicEvents_append, execute_append]
    change (_ ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
      publicEvents [setBitIndex] (execute copyOne (oneCopyInput c.cpu)) = _
    rw [copies_one_effect _ live]
    rfl
  rw [observations argS.oneLive, observations bs.oneLive]
  exact congrArg₂ List.append (congrArg₂ List.append pref middle) tail

theorem initialize_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    initEvents a.cpu = initEvents b.cpu := by
  have argS := a.setup_pointers
  have bs := b.setup_pointers
  have frame := frame_public saveSlots 72 argS.entryLive bs.entryLive (argS.entryPC.trans bs.entryPC.symm)
    (by rw [argS.entrySP, bs.entrySP, same.slots])
  exact congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (inverse_prefix_public same) frame) (input_copy_public same))
    (one_copy_public same)

theorem body_public {base : Val} {a b : Invocation base} (same : SamePublic a b) : bodyEvents a.cpu = bodyEvents b.cpu := by
  have argS := a.setup_pointers
  have bs := b.setup_pointers
  have ap := a.initial_resources
  have bp := b.initial_resources
  have exp := argS.scanExp.trans bs.scanExp.symm
  have scan := scan_public ap bp argS.scanPC bs.scanPC exp argS.scanIndex bs.scanIndex
  obtain ⟨_, ar, ac, ai, am, ak⟩ := scan_path ap argS.scanPC argS.scanIndex
  obtain ⟨_, br, bc, bi, bm, bk⟩ := scan_path bp bs.scanPC bs.scanIndex
  have keep (r : GPR) (p : GPR.rax ≠ r) (q : GPR.rcx ≠ r) (u : GPR.r12 ≠ r) (before : (initialized a.cpu).regs.get r = (initialized b.cpu).regs.get r) :
      (roundStart a.cpu).regs.get r = (roundStart b.cpu).regs.get r :=
    (ak r p q u).trans (before.trans (bk r p q u).symm)
  have ptr : RoundPointers (roundStart a.cpu) (roundStart b.cpu) :=
    ⟨keep .rsp (by decide) (by decide) (by decide) (argS.scanSP.trans (same.accumulator.trans bs.scanSP.symm)),
      keep .rbp (by decide) (by decide) (by decide) exp⟩
  have input {c : Invocation base} (mem : (roundStart c.cpu).mem = (initialized c.cpu).mem)
      (sp : (roundStart c.cpu).regs.get .rsp = (initialized c.cpu).regs.get .rsp) :
      (Crypto.P256.ModAdd.X86_64.readLimbs (roundStart c.cpu).mem (copyAddress (roundStart c.cpu))).value = encodeValue (originalFr c.cpu) := by
    rw [mem, show copyAddress (roundStart c.cpu) = _ from congrArg (· + 32#64) sp]
    exact c.initial_words.2
  have one {c : Invocation base} (mem : (roundStart c.cpu).mem = (initialized c.cpu).mem)
      (sp : (roundStart c.cpu).regs.get .rsp = (initialized c.cpu).regs.get .rsp) :
      (Crypto.P256.ModAdd.X86_64.readLimbs (roundStart c.cpu).mem (accumulator (roundStart c.cpu))).value = encodeValue Fr.one := by
    rw [mem, show accumulator (roundStart c.cpu) = _ from sp]
    exact c.initial_words.1
  have spA := ak .rsp (by decide) (by decide) (by decide)
  have spB := bk .rsp (by decide) (by decide) (by decide)
  have tail := ar.loop_public br ac bc ptr 254 (by decide) ai bi (originalFr a.cpu) (originalFr b.cpu) Fr.one Fr.one
    (input am spA) (input bm spB) (one am spA) (one bm spB)
  exact congrArg₂ List.append scan tail

theorem output_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    outputEvents a.cpu = outputEvents b.cpu := by
  have ar := a.output_ready
  have br := b.output_ready
  have av := a.body
  have bv := b.body
  have head : publicEvents resultCursors (bodyOutput a.cpu) = publicEvents resultCursors (bodyOutput b.cpu) := by
    apply pure_observe (pc := av.pc.trans bv.pc.symm) (liveS := ar.live) (liveT := br.live)
    · intro i hit s
      simp only [resultCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · decide +kernel
  have pc : (outputReady a.cpu).rip = (outputReady b.cpu).rip :=
    (result_cursors _ av.live).2.2.2.1.trans
      ((congrArg (· + 7#64) (av.pc.trans bv.pc.symm)).trans (result_cursors _ bv.live).2.2.2.1.symm)
  have tail : publicEvents copies (outputReady a.cpu) = publicEvents copies (outputReady b.cpu) := by
    rw [copy_trace _ _ ar.live, copy_trace _ _ br.live, pc, ar.source, br.source, ar.target, br.target,
      same.accumulator, show (outputArea a.cpu).base = (outputArea b.cpu).base from same.output]
  rw [outputEvents, outputEvents, outputSetup, publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

theorem trace_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    serialEvents a.cpu = serialEvents b.cpu := by
  obtain ⟨ap, ax, al⟩ := a.output_regs
  obtain ⟨bp, bx, bl⟩ := b.output_regs
  have power := return_public 72#64 al bl (ap.trans bp.symm) (ax.trans (same.accumulator.trans bx.symm))
  obtain ⟨atPC, ast, _, ali⟩ := a.power_return_facts
  obtain ⟨bt, bst, _, bli⟩ := b.power_return_facts
  have last := return_public 8#64 ali bli (atPC.trans bt.symm) (by rw [ast, bst, same.slots])
  exact congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (initialize_public same) (body_public same)) (output_public same)) power) last

end Crypto.Kzg.FrInverse.X86_64
