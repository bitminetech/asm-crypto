import Proofs.Secp256k1PointAffine.X86Result
import Proofs.Secp256k1PointAffine.X86ProductTrace

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (popInstruction releaseFrame release_step)
open Crypto.Poly1305.X86_64 (execute_append storeImmediate store_immediate_effect)
open Crypto.Kzg.FrMul.X86_64 (push_observe restore_observe observe)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

structure SameEntry (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  ret : s.mem.readSize .q (returnBuffer s).base = t.mem.readSize .q (returnBuffer t).base

theorem parent_trace_append (left right : List Instr) (s : Cpu) :
    parentTrace (left ++ right) s = parentTrace left s ++ parentTrace right (execute left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, parentTrace, execute, List.foldl_cons, ih]

private def pureTrace (pc : Val) : List Instr → List Event
  | [] => []
  | op :: tail => (pc, op, []) :: pureTrace (pc + BitVec.ofNat 64 op.len) tail

private theorem pure_path (ops : List Instr) (s : Cpu) (live : (execute ops s).ms = none)
    (safe : ∀ i ∈ ops, (wrapperShape i.op).isSome = true ∧ Crypto.X86_64.linear i = true ∧
      ∀ t : Cpu, Image.parent.observes t i = some []) :
    parentTrace ops s = pureTrace s.rip ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    have form := wrapper_form (safe op List.mem_cons_self).1
    have start := Crypto.Poly1305.X86_64.execute_live_before (op :: tail) s live
    have rest : (execute tail (step op s)).ms = none := live
    have after := Crypto.Poly1305.X86_64.execute_live_before tail (step op s) rest
    have pc := form.next_pc start after (safe op List.mem_cons_self).2.1
    rw [parentTrace, pureTrace, (safe op List.mem_cons_self).2.2 s, Option.getD_some,
      ih _ rest (fun instr mem => safe instr (List.mem_cons_of_mem _ mem)), pc]

private theorem pushes_trace (slots : List (GPR × Nat)) (s : Cpu) :
    parentTrace (slots.map fun (reg, width) => ⟨.push .q (.reg reg), width⟩) s =
      observe (slots.map fun (reg, width) => ⟨.push .q (.reg reg), width⟩) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨reg, len⟩ := slot
    simp only [List.map_cons, parentTrace, observe, ih]
    rfl

private theorem pops_trace (slots : List (GPR × Nat)) (s : Cpu) :
    parentTrace (slots.map popInstruction ++ [returnInstr]) s =
      observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨reg, len⟩ := slot
    simp only [List.map_cons, List.cons_append, parentTrace, observe, ih]
    rfl

private theorem enter_public {s t : Cpu} (same : SameEntry s t) (a : s.ms = none) (b : t.ms = none) :
    parentTrace enter s = parentTrace enter t := by
  let pushes := saveSlots.map fun (r, n) => (⟨.push .q (.reg r), n⟩ : Instr)
  have pre : observe pushes s = observe pushes t := push_observe saveSlots a b same.pc same.stack
  have pushed_pc (q : Cpu) (live : q.ms = none) : (execute pushes q).rip = q.rip + 4#64 := by
    change (X86.run pushes q).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp [pushes, saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  have pushed := (pushed_pc s a).trans ((congrArg (fun p => p + 4#64) same.pc).trans (pushed_pc t b).symm)
  have shape : enter = pushes ++ [⟨.bin .sub .q (.reg .rsp) (.imm 96#64), 4⟩] := rfl
  rw [shape, parent_trace_append, parent_trace_append, pushes_trace, pushes_trace, pre]
  change _ ++ [((execute pushes s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 96#64), 4⟩ : Instr), [])] = _
  rw [pushed]
  rfl

private theorem save_pointers_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : (execute savePointers s).ms = none) (lt : (execute savePointers t).ms = none) :
    parentTrace savePointers s = parentTrace savePointers t := by
  have noData : ∀ i ∈ savePointers, (wrapperShape i.op).isSome = true ∧ Crypto.X86_64.linear i = true ∧
      ∀ cpu, Image.parent.observes cpu i = some [] := by
    intro i hit
    simp only [savePointers, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩
  rw [pure_path _ _ ls noData, pure_path _ _ lt noData, pc]

private theorem opening_public {s t : Cpu} (same : SameEntry s t) (a : s.ms = none) (b : t.ms = none) :
    parentTrace (enter ++ savePointers) s = parentTrace (enter ++ savePointers) t := by
  have currentPC : (execute enter s).rip = (execute enter t).rip := by
    change (execute (enter) s).rip =
      (execute (enter) t).rip
    rw [enter, caller_enter_execution _ _ _ a, caller_enter_execution _ _ _ b,
      (entered_caller_state s 96#64 4).2.1, (entered_caller_state t 96#64 4).2.1, same.pc]
  rw [parent_trace_append, parent_trace_append, enter_public same a b,
    save_pointers_public currentPC (by exact (open_frame_effect s a).live) (by exact (open_frame_effect t b).live)]

private theorem stores_public (stores : List (Val × Val)) {s t : Cpu}
    (samePC : s.rip = t.rip) (sameSP : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (stores.map fun (off, v) => storeImmediate .rsp off v 9) s =
      parentTrace (stores.map fun (off, v) => storeImmediate .rsp off v 9) t := by
  induction stores generalizing s t with
  | nil => rfl
  | cons word tail ih =>
    obtain ⟨off, val⟩ := word
    have seen (s : Cpu) : Image.parent.observes s (storeImmediate .rsp off val 9) =
        some [⟨true, s.regs.get .rsp + off, 8⟩] := by
      simp [Image.observes, storeImmediate, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, BitVec.add_comm]
    simp only [List.map_cons, parentTrace, seen, Option.getD_some, samePC, sameSP]
    congr 1
    rw [store_immediate_effect _ _ _ _ _ liveS, store_immediate_effect _ _ _ _ _ liveT]
    exact ih (congrArg (fun p => p + 9#64) samePC) sameSP liveS liveT

private theorem seed_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : parentTrace initializeOne s = parentTrace initializeOne t := by
  have code : initializeOne = ([(32, 1), (40, 0), (48, 0), (56, 0)] : List (Val × Val)).map
    (fun (off, word) => storeImmediate .rsp off word 9) := by decide +kernel
  rw [code]
  exact stores_public _ pc sp ls lt

private theorem call_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : powerEntryEvents s = powerEntryEvents t := by
  have noData : ∀ i ∈ powerArguments, (wrapperShape i.op).isSome = true ∧ Crypto.X86_64.linear i = true ∧
      ∀ cpu, Image.parent.observes cpu i = some [] := by
    intro i hit
    simp only [powerArguments, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩
  have rs := prepare_power s ls
  have rt := prepare_power t lt
  have first := pure_path powerArguments s (by exact rs.live) noData
  have second := pure_path powerArguments t (by exact rt.live) noData
  have argsPC := rs.pc.trans ((congrArg (fun p => p + 17#64) pc).trans rt.pc.symm)
  have argsSP := rs.linkStack.trans (sp.trans rt.linkStack.symm)
  dsimp only [powerEntryEvents]
  rw [first, second, pc, argsPC, argsSP]

private theorem entry_public {s t : Cpu} (same : SameEntry s t)
    (a : s.ms = none) (b : t.ms = none) : entryEvents s = entryEvents t := by
  have sa := open_frame_effect s a
  have ta := open_frame_effect t b
  have pc := sa.pc.trans ((congrArg (fun p => p + 21#64) same.pc).trans ta.pc.symm)
  have sp := sa.stack.trans ((congrArg (fun p => p - 120#64) same.stack).trans ta.stack.symm)
  have sb := seed_frame_effect (openFrame s) sa.live
  have tb := seed_frame_effect (openFrame t) ta.live
  have pc' := sb.pc.trans ((congrArg (fun p => p + 36#64) pc).trans tb.pc.symm)
  have sp' := (congrArg (fun r : Regs => r.get .rsp) sb.registers).trans
    (sp.trans ((congrArg (fun r : Regs => r.get .rsp) tb.registers).symm))
  unfold entryEvents
  rw [opening_public same a b, seed_public pc sp sa.live ta.live,
    call_public pc' sp' (sb.live.trans sa.live) (tb.live.trans ta.live)]

private theorem exponentiation_public {base : Val} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SameEntry s t)
    (x y : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base))
    (xp : x.cpu = powerEntry s) (yp : y.cpu = powerEntry t)
    (ex : Crypto.Secp256k1.ModPow.X86_64.initialExp x.cpu = exponent)
    (ey : Crypto.Secp256k1.ModPow.X86_64.initialExp y.cpu = exponent) : x.trace = y.trace := by
  obtain ⟨_, sa, sb, sx⟩ := left.enter_power
  obtain ⟨_, ta, tb, tx⟩ := right.enter_power
  have publicRegs (r : GPR) (h : (openFrame s).regs.get r = (openFrame t).regs.get r) :
      (seedFrame (openFrame s)).regs.get r = (seedFrame (openFrame t)).regs.get r := by rw [sb.registers, tb.registers, h]
  have stack := publicRegs .rsp (sa.stack.trans ((congrArg (fun p => p - 120#64) same.stack).trans ta.stack.symm))
  have input := publicRegs .rbp (sa.input.trans (same.input.trans ta.input.symm))
  have pool := publicRegs .r15 (sa.pool.trans ((congrArg (fun p => p + 0x658#64) same.pc).trans ta.pool.symm))
  apply Crypto.Secp256k1.ModPow.X86_64.Invocation.public_trace
  refine ⟨?_, ex.trans ey.symm, ?_⟩
  · rw [xp, yp]
    exact ⟨sx.stack.trans ((congrArg (fun p => p - 8#64) stack).trans tx.stack.symm),
      sx.input.trans ((congrArg (fun p => p + 64#64) input).trans tx.input.symm),
      sx.exponent.trans tx.exponent.symm, sx.pool.trans (pool.trans tx.pool.symm), sx.output.trans (stack.trans tx.output.symm)⟩
  · rw [xp, yp]
    exact sx.link.trans tx.link.symm

private theorem closing_public {s t : Cpu} (samePC : s.rip = t.rip)
    (sameSP : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace leave s = parentTrace leave t := by
  have sameP : (releaseFrame s 96#64 4).rip = (releaseFrame t 96#64 4).rip :=
    congrArg (fun p => p + BitVec.ofNat 64 4) samePC
  have sameS : (releaseFrame s 96#64 4).regs.get .rsp = (releaseFrame t 96#64 4).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sameSP]
  let add : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 96#64), 4⟩
  change parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) s =
    parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) t
  have operational (cpu : Cpu) (running : cpu.ms = none) : step add cpu = releaseFrame cpu 96#64 4 :=
    release_step _ _ _ running
  have seen (cpu : Cpu) : Image.parent.observes cpu add = some [] := rfl
  simp only [parentTrace, operational s ls, operational t lt, seen, Option.getD_some, samePC]
  rw [pops_trace, pops_trace, restore_observe returnSlots (s := releaseFrame s 96#64 4) (t := releaseFrame t 96#64 4) ls lt sameP sameS (by decide +kernel)]

theorem Invocation.execute_pair_transcript {base : Val} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SameEntry s t) :
    ∃ outS outT trace, LinkedReplay (family base) a s trace outS ∧ LinkedReplay (family base) b t trace outT ∧
      Result s outS left.inputPoint ∧ Result t outT right.inputPoint ∧
      ∃ (mid : Cpu) (power : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base)),
        trace = transcript s mid power.trace := by
  obtain ⟨p, cp, first, ra, pa, aWork, aCpu, ea⟩ := left.execute
  obtain ⟨q, cq, second, rb, pb, bWork, bCpu, eb⟩ := right.execute
  have work : SameWork p q := ⟨pa.pc.trans pb.pc.symm,
    pa.sp.trans ((congrArg (fun z => z - 120#64) same.stack).trans pb.sp.symm),
    pa.input.trans (same.input.trans pb.input.symm), pa.output.trans (same.output.trans pb.output.symm),
    pa.pool.trans pb.pool.symm⟩
  have eq : transcript s p cp.trace = transcript t q cq.trace := by
    unfold transcript
    rw [entry_public same left.live right.live,
      exponentiation_public left right same cp cq aCpu bCpu ea eb,
      products_trace_public work pa.pc aWork.control bWork.control,
      closing_public (aWork.pc.trans bWork.pc.symm)
        (aWork.frame.stack.trans (work.stack.trans bWork.frame.stack.symm)) aWork.live bWork.live]
  exact ⟨_, _, _, first, eq.symm ▸ second, ra, rb, _,cp,rfl⟩

theorem Invocation.execute_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : Invocation base a s) (right : Invocation base b t) (same : SameEntry s t) :
    ∃ outS outT trace, LinkedReplay (family base) a s trace outS ∧ LinkedReplay (family base) b t trace outT ∧
      Result s outS left.inputPoint ∧ Result t outT right.inputPoint := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := left.execute_pair_transcript right same
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

end Crypto.Secp256k1.PointAffine.X86_64
