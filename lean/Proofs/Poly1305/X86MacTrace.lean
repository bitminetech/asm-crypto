import Proofs.Poly1305.X86MacFinish
import Proofs.Poly1305.X86BlocksTrace

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event dataAccesses operandAccess)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnCode)

structure SameMacPublic {base : Word} (a b : MacInvocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  key : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  message : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  tag : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  offset : a.message.offset = b.message.offset
  length : a.message.bytes.size = b.message.bytes.size
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem SameMacPublic.workspace {base a b} (same : @SameMacPublic base a b) :
    macWorkspace a.cpu = macWorkspace b.cpu := by simp only [macWorkspace, callerStack, same.stack]

theorem SameMacPublic.payload {base a b} (same : @SameMacPublic base a b) :
    (macPayloadRegion a.cpu a.message).base = (macPayloadRegion b.cpu b.message).base := by
  simp only [macPayloadRegion, same.message, same.offset]

theorem SameMacPublic.remainder {base a b} (same : @SameMacPublic base a b) :
    (macRemainder a).size = (macRemainder b).size := by rw [mac_remainder_size, mac_remainder_size, same.length]

private theorem push_data_public (slots : List (GPR × Nat)) {s t : Cpu}
    (liveS : s.ms = none) (liveT : t.ms = none) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    dataEvents (slots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++
      [⟨.bin .sub .q (.reg .rsp) (.imm 104#64), 4⟩]) s =
    dataEvents (slots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++
      [⟨.bin .sub .q (.reg .rsp) (.imm 104#64), 4⟩]) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot rest ih =>
    have effect (u : Cpu) (live : u.ms = none) :
        step ⟨.push .q (.reg slot.1), slot.2⟩ u = saveRegister u slot := by
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    simp only [List.map_cons, List.cons_append, dataEvents, effect _ liveS, effect _ liveT]
    change ((some [⟨true, s.regs.get .rsp - 8#64, 8⟩] : Option (List DataAccess)).bind
      fun now => (dataEvents _ (saveRegister s slot)).map (now ++ ·)) =
      ((some [⟨true, t.regs.get .rsp - 8#64, 8⟩] : Option (List DataAccess)).bind
        fun now => (dataEvents _ (saveRegister t slot)).map (now ++ ·))
    have later := ih (s := saveRegister s slot) (t := saveRegister t slot)
      liveS liveT (by simp only [saveRegister, Regs.get_set_same, stack])
    rw [stack]
    simp only [Option.bind_some]
    exact congrArg (Option.map ([⟨true, t.regs.get .rsp - 8#64, 8⟩] ++ ·)) later

set_option maxRecDepth 8192 in
private theorem header_data (s : Cpu) (live : s.ms = none) :
    dataEvents macHeader s = some [readWord (s.regs.get .rsi + 8#64), readWord (s.regs.get .rsi + 16#64)] := by
  let first := step (move .rbx .rdi) s
  let second := step (loadWord .rbp .rsi 8#64 4) first
  let third := step (addReg .rbp .rsi) second
  have firstLive : first.ms = none := by rw [show first = _ from move_effect _ _ _ live]; exact live
  have secondLive : second.ms = none := by rw [show second = _ from load_word_effect _ _ _ _ _ firstLive]; exact firstLive
  have input₁ : first.regs.get .rsi = s.regs.get .rsi := by
    rw [show first = _ from move_effect _ _ _ live]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi)
  have input₂ : second.regs.get .rsi = s.regs.get .rsi := by
    rw [show second = _ from load_word_effect _ _ _ _ _ firstLive, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rsi)]
    exact input₁
  have input₃ : third.regs.get .rsi = s.regs.get .rsi := by
    rw [show third = _ from step_add_reg_reg _ _ _ secondLive]
    simp only [Cpu.setRip, Cpu.setFlags, Cpu.setReg, Value.writeView_q, Regs.get_set_ne _ _ _ _ (by decide : .rbp ≠ GPR.rsi)]
    exact input₂
  change some [readWord ((fromReg .rsi 8#64).addr first (first.rip + 4#64)),
    readWord ((fromReg .rsi 16#64).addr third (third.rip + 4#64))] = _
  simp [fromReg, Ea.addr, Ea.offset, input₁, input₃, BitVec.add_comm]

private theorem start_public {base a b} (same : @SameMacPublic base a b) :
    startObservations a.cpu = startObservations b.cpu := by
  let s := execute (callerEnter 104#64 4) a.cpu
  let t := execute (callerEnter 104#64 4) b.cpu
  have firstS := caller_enter_execution a.cpu 104#64 4 a.live
  have firstT := caller_enter_execution b.cpu 104#64 4 b.live
  obtain ⟨liveS, pcS, regsS, _⟩ := entered_caller_state a.cpu 104#64 4
  obtain ⟨liveT, pcT, regsT, _⟩ := entered_caller_state b.cpu 104#64 4
  have awakeS : s.ms = none := by rw [show s = _ from firstS, liveS]; exact a.live
  have awakeT : t.ms = none := by rw [show t = _ from firstT, liveT]; exact b.live
  have first := fragment_public caller_frames_checked.1 (a.pc.trans b.pc.symm) awakeS awakeT
    (push_data_public saveSlots a.live b.live same.stack)
  have next : s.rip = t.rip := by rw [show s = _ from firstS, show t = _ from firstT, pcS, pcT, a.pc, b.pc]
  have inp : s.regs.get .rsi = t.regs.get .rsi := by
    rw [show s = _ from firstS, show t = _ from firstT, regsS, regsT]
    simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)] using same.message
  have last := fragment_public mac_fragments_checked.1 next
    (mac_header_effect s awakeS).2.1 (mac_header_effect t awakeT).2.1
    (by rw [header_data _ awakeS, header_data _ awakeT, inp])
  exact congrArg₂ List.append first last

private theorem call_public (label : CallLabel) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : callTrace label s = callTrace label t := by
  simp only [callTrace, pc, stack]

theorem MacInitTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (left : MacInitTrace a events) (right : MacInitTrace b other) : events = other := by
  obtain ⟨s, _, one, e, startS, siteS, bodyS⟩ := left.trace
  obtain ⟨t, _, two, f, startT, siteT, bodyT⟩ := right.trace
  have stack := startS.stack.trans (same.workspace.trans startT.stack.symm)
  have pc := startS.pc.trans startT.pc.symm
  have body := init_public_trace bodyS bodyT ⟨rfl, by
    change (enteredCall base .macInit s).regs.get .rdi = (enteredCall base .macInit t).regs.get .rdi
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), startS.key, startT.key]
    exact same.key, by
    change (enteredCall base .macInit s).regs.get .rsi = (enteredCall base .macInit t).regs.get .rsi
    rw [enteredCall_reg _ _ _ _ (by decide), enteredCall_reg _ _ _ _ (by decide), startS.state, startT.state, same.workspace],
    by simp only [linkPtr, enteredCall, Regs.get_set_same, stack]⟩
  rw [e, f, start_public same]
  exact congrArg (_ ++ ·) (siteS.observation.trans ((congrArg₂ List.append (call_public .macInit pc stack) body).trans siteT.observation.symm))

theorem MacBlocksTrace.public {base a b label pad x y n m events other} (same : @SameMacPublic base a b)
    (ptr : x = y) (count : n = m) (left : MacBlocksTrace a label pad x n events)
    (right : MacBlocksTrace b label pad y m other) : events = other := by
  obtain ⟨s, pcS, spS, dstS, srcS, ctrlS, nS, e, entryS, bodyS⟩ := left.trace
  obtain ⟨t, pcT, spT, dstT, srcT, ctrlT, nT, f, entryT, bodyT⟩ := right.trace
  have stack := spS.trans (same.workspace.trans spT.symm)
  have body := blocks_public entryS entryT
    ⟨⟨rfl, by simp only [enteredCall, Regs.get_set_same, stack], dstS.trans (same.workspace.trans dstT.symm),
      srcS.trans (ptr.trans srcT.symm)⟩,
      ctrlS.trans ((congrArg macControl same.workspace).trans ctrlT.symm), nS.trans (count.trans nT.symm)⟩ bodyS bodyT
  exact e.trans ((congrArg₂ List.append (call_public label (pcS.trans pcT.symm) stack) body).trans f.symm)

theorem MacFullTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (left : MacFullTrace a events) (right : MacFullTrace b other) : events = other := by
  obtain ⟨s, firstS, lastS, e, initS, pcS, liveS, spS, blockS⟩ := left.trace
  obtain ⟨t, firstT, lastT, f, initT, pcT, liveT, spT, blockT⟩ := right.trace
  have args := fragment_public mac_fragments_checked.2.1 (pcS.trans pcT.symm)
    (mac_full_args_effect s liveS).2.2.1 (mac_full_args_effect t liveT).2.2.1
    (by rw [mac_full_args_data s liveS, mac_full_args_data t liveT, spS, spT, same.workspace])
  rw [e, f, initS.public same initT, args,
    blockS.public same same.payload (congrArg macFullLength same.length) blockT]

private theorem guard_data (s : Cpu) : dataEvents macTailGuard s = some [] := rfl

theorem MacGuardTrace.public {base : Word} {a b : MacInvocation base} {events other} (left : MacGuardTrace a events)
    (right : MacGuardTrace b other) : events = other := by
  obtain ⟨s, pcS, _, liveS, e⟩ := left.trace
  obtain ⟨t, pcT, _, liveT, f⟩ := right.trace
  rw [e, f]
  exact fragment_public mac_fragments_checked.2.2.1 ((mac_guard_pc pcS).trans (mac_guard_pc pcT).symm)
    liveS liveT (by rw [guard_data, guard_data])

private theorem copy_public (s t : Cpu) (n count : Nat)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (src : macTailSource s = macTailSource t)
    (liveS : s.ms = none) (liveT : t.ms = none) (canS : canonical s.rip = true) (canT : canonical t.rip = true)
    (indexS : s.regs.get .rcx = 0#64) (indexT : t.regs.get .rcx = 0#64)
    (nS : macTailCount s = count) (nT : macTailCount t = count) (positive : 0 < count) (small : count < 16)
    (fits : n ≤ count)
    (apartS : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - macTailTarget s).toNat)
    (apartT : ∀ i < macTailCount t, 16 ≤ (macTailSource t + BitVec.ofNat 64 i - macTailTarget t).toNat) :
    observations (macTailCopies n) s = observations (macTailCopies n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have factsS (m : Nat) (h : m ≤ count) := mac_copy_prefix s m liveS canS indexS
      (nS.symm ▸ positive) (nS.symm ▸ small) (nS.symm ▸ h) apartS
    have factsT (m : Nat) (h : m ≤ count) := mac_copy_prefix t m liveT canT indexT
      (nT.symm ▸ positive) (nT.symm ▸ small) (nT.symm ▸ h) apartT
    have s0 := factsS n (by omega)
    have t0 := factsT n (by omega)
    have s1 := factsS (n + 1) fits
    have t1 := factsT (n + 1) fits
    simp only [macTailCopies, execute_append] at s1 t1
    rw [macTailCopies, observations_append, observations_append, ih (by omega)]
    congr 1
    have samePC : (execute (macTailCopies n) s).rip = (execute (macTailCopies n) t).rip := by
      rw [s0.pc, t0.pc, nS, nT, pc]
    refine fragment_public mac_fragments_checked.2.2.2.2.1 samePC s1.live t1.live ?_
    rw [mac_tail_copy_accesses _ s0.live, mac_tail_copy_accesses _ t0.live, s0.source, t0.source, src,
        s0.index, t0.index, macTailTarget, macTailTarget, s0.stack, t0.stack, stack]

theorem MacTailPrepTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (positive : 0 < (macRemainder a).size) (left : MacTailPrepTrace a events)
    (right : MacTailPrepTrace b other) : events = other := by
  obtain ⟨s, u, w, first, e, gS, pcS, liveS, spS, pcu, lu, su, iu, nu, srcu, cu, au, pw, sw, nw, liveW, lw⟩ := left.trace
  obtain ⟨t, v, z, last, f, gT, pcT, liveT, spT, pcv, lv, sv, iv, nv, srcv, cv, av, pz, sz, nz, liveZ, lz⟩ := right.trace
  have setup := fragment_public mac_fragments_checked.2.2.2.1 (pcS.trans pcT.symm) (mac_tail_setup_effect s liveS).2.2.1 (mac_tail_setup_effect t liveT).2.2.1 (by
    rw [mac_tail_setup_accesses _ liveS, mac_tail_setup_accesses _ liveT, macTailTarget, macTailTarget, spS, spT, same.workspace])
  let n := (macRemainder a).size
  have small : n < 16 := by change (macRemainder a).size < 16; rw [mac_remainder_size]; omega
  have copies := copy_public u v n n (pcu.trans pcv.symm) (su.trans (same.workspace.trans sv.symm))
    (by rw [srcu, srcv, same.payload, same.length]) lu lv cu cv iu iv nu (nv.trans same.remainder.symm) positive small le_rfl au av
  have args := fragment_public mac_fragments_checked.2.2.2.2.2.1 (pw.trans pz.symm) lw lz (by
    rw [mac_tail_args_accesses w liveW, mac_tail_args_accesses z liveZ, macTailTarget, macTailTarget, sw, sz, same.workspace, nw, nz, same.remainder])
  rw [e, f, gS.public gT, setup, ← same.remainder, copies, args]

theorem MacAbsorbedTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (left : MacAbsorbedTrace a events) (right : MacAbsorbedTrace b other) : events = other := by
  obtain ⟨first, fullS, e⟩ := left.trace
  obtain ⟨last, fullT, f⟩ := right.trace
  have earlier := fullS.public same fullT
  by_cases empty : (macRemainder a).size = 0
  · rw [if_pos empty] at e
    rw [if_pos (same.remainder.symm.trans empty)] at f
    obtain ⟨g, rfl, gS⟩ := e
    obtain ⟨h, rfl, gT⟩ := f
    rw [earlier, gS.public gT]
  · rw [if_neg empty] at e
    rw [if_neg (fun h => empty (same.remainder.trans h))] at f
    obtain ⟨g, bS, rfl, gS, callS⟩ := e
    obtain ⟨h, bT, rfl, gT, callT⟩ := f
    have src : macTailBuffer a.cpu = macTailBuffer b.cpu := by simp only [macTailBuffer, same.workspace]
    rw [earlier, gS.public same (Nat.pos_of_ne_zero empty) gT, callS.public same src rfl callT]

private theorem emit_args_data (s : Cpu) : dataEvents macEmitArgs s = some [] := rfl

theorem MacEmitTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (left : MacEmitTrace a events) (right : MacEmitTrace b other) : events = other := by
  obtain ⟨s, firstS, lastS, e, obsS, pcS, liveS, cS, spS, aS, tS, lS, bodyS⟩ := left.trace
  obtain ⟨t, firstT, lastT, f, obsT, pcT, liveT, cT, spT, aT, tT, lT, bodyT⟩ := right.trace
  have args := fragment_public mac_fragments_checked.2.2.2.2.2.2.1 (pcS.trans pcT.symm)
    (mac_emit_args_effect s liveS).2.2.1 (mac_emit_args_effect t liveT).2.2.1
    (by rw [emit_args_data, emit_args_data])
  have stack := spS.trans (same.workspace.trans spT.symm)
  have tag : (macTagRegion a.cpu).base = (macTagRegion b.cpu).base := same.tag
  have body := emit_public_trace bodyS bodyT
    ⟨rfl, aS.trans (same.workspace.trans aT.symm), tS.trans (tag.trans tT.symm),
      by simp only [linkPtr, enteredCall, Regs.get_set_same, stack]⟩
  have call := call_public .macEmit (cS.trans cT.symm) stack
  rw [e, f, obsS.public same obsT, args]
  exact congrArg (_ ++ ·) (lS.trans ((congrArg₂ List.append call body).trans lT.symm))

private theorem success_data (s : Cpu) : dataEvents macSuccess s = some [] := rfl

private theorem success_live (s : Cpu) (live : s.ms = none) : (execute macSuccess s).ms = none := by
  rw [macSuccess, execute]
  change (step (immediate .rax 0#64) s).ms = none
  rw [immediate_effect _ _ _ (by decide) live]
  exact live

theorem MacTrace.public {base a b events other} (same : @SameMacPublic base a b)
    (left : MacTrace a events) (right : MacTrace b other) : events = other := by
  obtain ⟨s, u, firstS, e, obsS, pcS, liveS, pu, su, lu, ru⟩ := left.trace
  obtain ⟨t, v, firstT, f, obsT, pcT, liveT, pv, sv, lv, rv⟩ := right.trace
  have success := fragment_public mac_fragments_checked.2.2.2.2.2.2.2 (pcS.trans pcT.symm)
    (success_live s liveS) (success_live t liveT) (by rw [success_data, success_data])
  have finish := fragment_public caller_frames_checked.2.1 (pu.trans pv.symm) ru rv (by
    rw [mac_return_observations u lu, mac_return_observations v lv, su, sv, same.workspace])
  rw [e, f, obsS.public same obsT, success, finish]

end Crypto.Poly1305.X86_64
