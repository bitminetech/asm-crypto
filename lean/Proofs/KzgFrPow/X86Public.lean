import Proofs.KzgFrPow.X86Finish
import Proofs.KzgFrPow.X86PublicBody
import Proofs.BlsG1Neg.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses execute_append)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnCode returnSlots release_step releaseFrame restoreSlot pop_step popInstruction)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Kzg.FrInverse.X86_64
  (copies copy_effect literal_copy_effect literal_copy_cursors
   insertedLiteral copies_one_effect resultCursors result_cursors)
open Crypto.BlsG1Neg.X86_64 (copyWord copyWordState copy_word_effect copy_word_public copySequence)

attribute [local irreducible] afterBody initialized outputCopied

private theorem frame_public (slots : List (GPR × Nat)) {s t : Cpu} (frame : Val)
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

private theorem copy_word_trace (s : Cpu) (live : s.ms = none) :
    publicEvents copyWord s = Crypto.BlsG1Neg.X86_64.copyEvents s.rip (s.regs.get .rcx) (s.regs.get .rdx) := by
  change Crypto.BlsG1Neg.X86_64.observations copyWord s = _
  exact Crypto.BlsG1Neg.X86_64.copy_word_events s live

theorem copy_trace (n : Nat) (s : Cpu) (live : s.ms = none) :
    publicEvents (copySequence n) s =
      Crypto.BlsG1Neg.X86_64.copyEventsSeries s.rip (s.regs.get .rcx) (s.regs.get .rdx) n := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨src, dst, pc, active, _⟩ := copy_word_public s
    rw [show copySequence (k + 1) = copyWord ++ copySequence k by simp [copySequence, List.replicate_succ],
      publicEvents_append, copy_word_trace s live, copy_word_effect _ live,
      ih _ (active.trans live), src, dst, pc]
    rfl

private theorem public_one_word (off : Val) (len : Nat) {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents (copyOneWord off len) s = publicEvents (copyOneWord off len) t := by
  let load : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
  let store : Instr := ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩
  have facts (u : Cpu) (live : u.ms = none) :
      publicEvents (copyOneWord off len) u =
        [(u.rip, load, [(⟨false, u.regs.get .rcx + off, 8⟩ : DataAccess)]),
         (u.rip + BitVec.ofNat 64 len, store, [(⟨true, u.regs.get .rdx + off, 8⟩ : DataAccess)])] := by
    change [(u.rip, load, (localAccesses u load).getD []),
      ((step load u).rip, store, (localAccesses (step load u) store).getD [])] = _
    have loadSeen : localAccesses u load = some [OneAccess u off false] := one_load_seen u off len
    have storeSeen : localAccesses (step load u) store = some [OneAccess (step load u) off true] := one_store_seen _ off len
    have effects := one_load_public u off len live
    rw [loadSeen, storeSeen]
    simp only [OneAccess, Option.getD_some, if_true, Bool.false_eq_true, if_false]
    rw [show (step load u).rip = _ from effects.1, show (step load u).regs.get .rdx = _ from effects.2]
  rw [facts s liveS, facts t liveT, pc, src, dst]

private def oneSites : List (Val × Nat) := [(0, 3), (8, 4), (16, 4), (24, 4)]

theorem copy_one_public {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents copyOne s = publicEvents copyOne t := by
  have general (entries : List (Val × Nat)) (s t : Cpu) (liveS : s.ms = none) (liveT : t.ms = none)
      (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
      publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) s =
        publicEvents (entries.flatMap (fun (off, length) => copyOneWord off length)) t := by
    induction entries generalizing s t with
    | nil => rfl
    | cons site tail ih =>
      obtain ⟨off, width⟩ := site
      simp only [List.flatMap_cons, publicEvents_append]
      rw [show execute (copyOneWord off width) s = _ from literal_copy_effect s off width liveS,
        show execute (copyOneWord off width) t = _ from literal_copy_effect t off width liveT]
      have a := literal_copy_cursors s off width
      have b := literal_copy_cursors t off width
      have tail := ih _ _ (a.2.2.trans liveS) (b.2.2.trans liveT)
        (congrArg (· + BitVec.ofNat 64 (2 * width)) pc)
        (a.1.trans (src.trans b.1.symm)) (a.2.1.trans (dst.trans b.2.1.symm))
      exact congrArg₂ List.append (public_one_word off width liveS liveT pc src dst) tail
  exact general oneSites s t liveS liveT pc src dst

private theorem restore_public (slots : List (GPR × Nat)) {s t : Cpu} (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (safe : ∀ r ∈ slots, r.1 ≠ .rsp) :
    publicEvents (slots.map popInstruction ++ [returnInstr]) s =
      publicEvents (slots.map popInstruction ++ [returnInstr]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, returnInstr, [(⟨false, s.regs.get .rsp, 8⟩ : Crypto.ARM64.Imported.DataAccess)])] =
      [(t.rip, returnInstr, [(⟨false, t.regs.get .rsp, 8⟩ : Crypto.ARM64.Imported.DataAccess)])]
    rw [pc, sp]
  | cons slot tail ih =>
    simp only [List.map_cons, List.cons_append, publicEvents, pop_step _ _ live, pop_step _ _ live']
    have event (u : Cpu) :
        localAccesses u (popInstruction slot) = some [⟨false, u.regs.get .rsp, 8⟩] := rfl
    have head : (s.rip, popInstruction slot, (localAccesses s (popInstruction slot)).getD []) =
        (t.rip, popInstruction slot, (localAccesses t (popInstruction slot)).getD []) := by
      rw [event, event, pc, sp]
    have after := ih (s := restoreSlot s slot) (t := restoreSlot t slot) live live'
      (by simp only [restoreSlot, pc])
      (by rw [restoreSlot, restoreSlot, Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self),
            Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same, Regs.get_set_same, sp])
      (fun r member => safe r (List.mem_cons_of_mem _ member))
    exact congrArg₂ List.cons head after

theorem return_public {s t : Cpu} (frame : Val) (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents (returnCode frame 4) s = publicEvents (returnCode frame 4) t := by
  have after := restore_public returnSlots (s := releaseFrame s frame 4) (t := releaseFrame t frame 4)
    live live' (by simp only [releaseFrame, pc]) (by simp only [releaseFrame, Regs.get_set_same, sp]) (by decide)
  let op : Instr := ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩
  change (s.rip, op, ([] : List Crypto.ARM64.Imported.DataAccess)) ::
    publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step op s) =
    (t.rip, op, []) :: publicEvents (returnSlots.map popInstruction ++ [returnInstr]) (step op t)
  rw [show step op s = _ from release_step s frame 4 live,
    show step op t = _ from release_step t frame 4 live', pc, after]

theorem PublicCall.slots {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    totalStack a.cpu = totalStack b.cpu := congrArg (fun p => Crypto.HMACSHA256.stackRegion p 200) same.stack

theorem PublicCall.accumulator {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    (accumulatorSlot a.cpu).base = (accumulatorSlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 48 32).base) same.slots

theorem PublicCall.base_copy {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    (copySlot a.cpu).base = (copySlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 80 32).base) same.slots

private theorem input_copy_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    publicEvents (copyInputCursors ++ copies) (savedPowerFrame a.cpu) = publicEvents (copyInputCursors ++ copies) (savedPowerFrame b.cpu) := by
  have argS := a.setup_pointers
  have bs := b.setup_pointers
  have head : publicEvents copyInputCursors (savedPowerFrame a.cpu) = publicEvents copyInputCursors (savedPowerFrame b.cpu) := by
    apply pure_observe (pc := argS.framePC.trans bs.framePC.symm) (liveS := argS.copiesLive) (liveT := bs.copiesLive)
    · intro i hit s
      simp only [copyInputCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl <;> rfl
    · decide +kernel
  have tail : publicEvents copies (baseCopyInput a.cpu) = publicEvents copies (baseCopyInput b.cpu) := by
    change publicEvents (copySequence 4) _ = publicEvents (copySequence 4) _
    rw [copy_trace _ _ argS.copiesLive, copy_trace _ _ bs.copiesLive, argS.copiesPC, bs.copiesPC, argS.src, bs.src, argS.dst, bs.dst,
      show (inputArea a.cpu).base = (inputArea b.cpu).base from same.source, same.base_copy]
  rw [ publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

private theorem one_ready {base : Val} (c : Invocation base) :
    (baseCopied c.cpu).rip = base + 0x54#64 ∧ (baseCopied c.cpu).ms = none := by
  have setup := c.setup_pointers
  have facts := copy_effect (baseCopyInput c.cpu) setup.copiesLive
  refine ⟨?_, facts.live⟩
  change (execute copies (baseCopyInput c.cpu)).rip = _
  rw [facts.pc, setup.copiesPC, BitVec.add_assoc]
  rfl

private theorem one_copy_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    publicEvents (([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]) (baseCopied a.cpu) = publicEvents (([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]) (baseCopied b.cpu) := by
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
  have pcA : (oneCopied a.cpu).rip = base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput a.cpu)).rip = _
    rw [inserted_pc, argS.onePC, BitVec.add_assoc]
    rfl
  have pcB : (oneCopied b.cpu).rip = base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput b.cpu)).rip = _
    rw [inserted_pc, bs.onePC, BitVec.add_assoc]
    rfl
  have tail : publicEvents [setBitIndex] (oneCopied a.cpu) = publicEvents [setBitIndex] (oneCopied b.cpu) := by
    change [((oneCopied a.cpu).rip, setBitIndex, ([] : List DataAccess))] =
      [((oneCopied b.cpu).rip, setBitIndex, [])]
    rw [pcA, pcB]
  have observations {c : Invocation base} (live : (oneCopyInput c.cpu).ms = none) :
      publicEvents (([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]) (baseCopied c.cpu) =
        (publicEvents addressOps (baseCopied c.cpu) ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
          publicEvents [setBitIndex] (oneCopied c.cpu) := by
    rw [ publicEvents_append, publicEvents_append, execute_append]
    change (_ ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
      publicEvents [setBitIndex] (execute copyOne (oneCopyInput c.cpu)) = _
    rw [show execute copyOne (oneCopyInput c.cpu) = oneCopied c.cpu from copies_one_effect _ live]
  rw [observations argS.oneLive, observations bs.oneLive]
  exact congrArg₂ List.append (congrArg₂ List.append pref middle) tail

theorem initialize_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    powEvents powerSetup a.cpu = powEvents powerSetup b.cpu := by
  have scalar : powerSetup.all (fun i => !checkedSIMD i) = true := by decide +kernel
  rw [scalar_events scalar, scalar_events scalar]
  have ap := a.setup_pointers
  have bp := b.setup_pointers
  have frame := frame_public saveSlots 104 ap.entryLive bp.entryLive (ap.entryPC.trans bp.entryPC.symm) same.stack
  have pieces (c : Invocation base) : publicEvents powerSetup c.cpu =
      (publicEvents powerFrame c.cpu ++ publicEvents (copyInputCursors ++ copies) (savedPowerFrame c.cpu)) ++
        publicEvents (([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]) (baseCopied c.cpu) := by
    rw [show powerSetup = (powerFrame ++ (copyInputCursors ++ copies)) ++
        (([locateOne, setAccumulator] ++ copyOne) ++ [setBitIndex]) by simp [powerSetup, List.append_assoc]]
    rw [publicEvents_append, publicEvents_append, power_frame_effect _ c.live]
    have executed : execute (powerFrame ++ (copyInputCursors ++ copies)) c.cpu = baseCopied c.cpu := by
      rw [execute_append, power_frame_effect _ c.live, execute_append]
      exact congrArg (execute copies) (show execute copyInputCursors (afterPowerFrame c.cpu) = baseCopyInput c.cpu from rfl)
    rw [executed]
    rfl
  rw [pieces a, pieces b]
  exact congrArg₂ List.append (congrArg₂ List.append frame (input_copy_public same)) (one_copy_public same)

theorem output_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    outputEvents a.cpu = outputEvents b.cpu := by
  have ar := a.output_ready
  have br := b.output_ready
  have av := a.body
  have bv := b.body
  have head : publicEvents resultCursors (afterBody a.cpu) = publicEvents resultCursors (afterBody b.cpu) := by
    apply pure_observe (pc := av.pc.trans bv.pc.symm) (liveS := ar.live) (liveT := br.live)
    · intro i hit s
      simp only [resultCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · decide +kernel
  have pc : (outputReady a.cpu).rip = (outputReady b.cpu).rip :=
    (result_cursors _ av.resources.live).2.2.2.1.trans
      ((congrArg (· + 7#64) (av.pc.trans bv.pc.symm)).trans (result_cursors _ bv.resources.live).2.2.2.1.symm)
  have tail : publicEvents copies (outputReady a.cpu) = publicEvents copies (outputReady b.cpu) := by
    change publicEvents (copySequence 4) _ = publicEvents (copySequence 4) _
    rw [copy_trace _ _ ar.live, copy_trace _ _ br.live, pc, ar.source, br.source, ar.target, br.target,
      same.accumulator, show (outputArea a.cpu).base = (outputArea b.cpu).base from same.destination]
  have scalar : outputSetup.all (fun i => !checkedSIMD i) = true := by decide +kernel
  rw [outputEvents, outputEvents, scalar_events scalar, scalar_events scalar, outputSetup, publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

theorem finish_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    finishEvents a.cpu = finishEvents b.cpu := by
  obtain ⟨ap, ax, al⟩ := a.output_regs
  obtain ⟨bp, bx, bl⟩ := b.output_regs
  have sa := status_facts (outputCopied a.cpu) al
  have sb := status_facts (outputCopied b.cpu) bl
  have pc : (cleared (outputCopied a.cpu)).rip = (cleared (outputCopied b.cpu)).rip := by
    rw [status_effect _ al, status_effect _ bl]
    change (outputCopied a.cpu).rip + 2#64 = (outputCopied b.cpu).rip + 2#64
    rw [ap, bp]
  have sp := sa.2.1.trans (ax.trans (same.accumulator.trans (bx.symm.trans sb.2.1.symm)))
  have post := return_public 104#64 sa.1 sb.1 pc sp
  have scalar : finishCode.all (fun i => !checkedSIMD i) = true := by decide +kernel
  rw [finishEvents, finishEvents, scalar_events scalar, scalar_events scalar]
  change ((outputCopied a.cpu).rip, statusZero, []) ::
    publicEvents (returnCode 104#64 4) (step statusZero (outputCopied a.cpu)) =
    ((outputCopied b.cpu).rip, statusZero, []) ::
    publicEvents (returnCode 104#64 4) (step statusZero (outputCopied b.cpu))
  change _ :: publicEvents (returnCode 104#64 4) (cleared (outputCopied a.cpu)) = _ :: publicEvents (returnCode 104#64 4) (cleared (outputCopied b.cpu))
  rw [ap, bp, post]

theorem trace_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    serialEvents a.cpu = serialEvents b.cpu :=
  congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (initialize_public same) (body_events_public same))
      (output_public same)) (finish_public same)

end Crypto.Kzg.FrPow.X86_64
