import Proofs.P256PointAffine.ARMResult
import Proofs.P256PointAffine.ARMProductTrace

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length frameEnterEvents
  enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave subImm emptyEvents nextEvent reserveLocals enter_caller)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters checkedFlow operations paired_flow)
open Crypto.BlsFp12Mul.ARM64 (view_pc view_sp view_reg)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure SameEntry (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x0 = t.readReg64 .x0
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem save_events (s : State) : decodedEvents savePointers s = emptyEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [savePointers, move, emptyEvents, nextEvent,
    decodedEvents, instructionObservation, Crypto.ARM64.Imported.dataAccesses,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setPC,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

private theorem opening_events {base : BitVec 64} (s : State) (c : Invocation base s) :
    decodedEvents (callerEnter 64 ++ savePointers) s =
      (frameEnterEvents s.pc s.sp 96#64 ++
        [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 160#64, []⟩]) ++
        emptyEvents (s.pc + 32#64) (s.sp - 160#64) 3 := by
  have aligned : s.spAligned = true := by
    simp [Arm64.State.spAligned, Crypto.P256.ModPow.ARM64.mask_aligned _ c.stackAlignment]
  have space := Crypto.HMACSHA256.stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
    (by have := c.stackAvailable; omega)
  have saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    Crypto.P256.ModPow.ARM64.mask_aligned _ space
  have sp : (reserveLocals (enteredState s 96#64) 64).sp = s.sp - 160#64 := by
    change s.sp - 96#64 - 64#64 = _
    bv_omega
  have pc : (reserveLocals (enteredState s 96#64) 64).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  rw [decodedEvents_append, enter_caller s 64 aligned saveAligned c.save_writes, save_events, sp, pc]
  congr 1
  rw [callerEnter, decodedEvents_append, save_code_events _ _ aligned saveAligned c.save_writes,
    enter_code _ _ aligned saveAligned c.save_writes]
  have allocate := Crypto.Poly1305.ARM64.reserve_locals (enteredState s 96#64) 64
  change frameEnterEvents s.pc s.sp 96#64 ++
    [instructionObservation (subImm .sp .sp 64) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 64) (enteredState s 96#64)).pc,
      (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 64) (enteredState s 96#64)).sp, []⟩] = _
  rw [allocate, pc, sp]
  rfl

private def seedFlow : PublicFlow :=
  (initializeOne.take 1).map (fun op => (op, [13#5])) ++ fixedRegisters [13#5] (initializeOne.drop 1)

private theorem seed_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (runDecoded initializeOne s).status = .Running) (liveT : (runDecoded initializeOne t).status = .Running) :
    decodedEvents initializeOne s = decodedEvents initializeOne t := by
  have flow : operations seedFlow = initializeOne ∧ checkedFlow [] seedFlow = true ∧
      needsFlags (operations seedFlow) = false := by decide +kernel
  have regs : PublicRegisters [] s t := ⟨pc, sp, fun _ h => nomatch h⟩
  have result := paired_flow seedFlow regs (fun h => by rw [flow.2.2] at h; contradiction) flow.2.1
    (flow.1.symm ▸ liveS) (flow.1.symm ▸ liveT)
  rw [flow.1] at result
  exact result.1

private theorem power_arguments_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (liveS : (powerArgumentsRun s).status = .Running) (liveT : (powerArgumentsRun t).status = .Running) :
    powerEntryEvents s = powerEntryEvents t := by
  let flow := fixedRegisters [] powerArguments
  have checked : operations flow = powerArguments ∧ checkedFlow [] flow = true ∧
      needsFlags (operations flow) = false := by decide +kernel
  have pub : PublicRegisters [] s t := ⟨pc, sp, fun _ h => nomatch h⟩
  have paired := paired_flow flow pub (fun h => by rw [checked.2.2] at h; contradiction) checked.2.1
    (checked.1.symm ▸ liveS) (checked.1.symm ▸ liveT)
  have ps : PowerPrepared s (powerArgumentsRun s) := prepare_power s
  have pt : PowerPrepared t (powerArgumentsRun t) := prepare_power t
  have pc' : (powerArgumentsRun s).pc = (powerArgumentsRun t).pc :=
    ps.pc.trans ((congrArg (fun x => x + 16#64) pc).trans pt.pc.symm)
  have sp' := ps.frame.stack.trans (sp.trans pt.frame.stack.symm)
  have branch := call_observation_public 116#64 pc' sp'
  have regs := paired.1
  rw [checked.1] at regs
  unfold powerEntryEvents
  exact congrArg₂ List.append regs (congrArg List.singleton branch)

private theorem entry_public {base : BitVec 64} {s t : State} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) : entryEvents s = entryEvents t := by
  obtain ⟨_, sa, ss, _⟩ := a.enter_power
  obtain ⟨_, ta, ts, _⟩ := b.enter_power
  have pc := sa.pc.trans ta.pc.symm
  have stack := sa.stack.trans ((congrArg (fun p => p - 160#64) same.stack).trans ta.stack.symm)
  have raw := seed_public pc stack (ss.live.trans sa.status) (ts.live.trans ta.status)
  have powerPC := ss.pc.trans ((congrArg (fun p => p + 16#64) pc).trans ts.pc.symm)
  have powerSP := ss.frame.stack.trans (stack.trans ts.frame.stack.symm)
  have power := power_arguments_public powerPC powerSP
    ((prepare_power _).live.trans (ss.live.trans sa.status)) ((prepare_power _).live.trans (ts.live.trans ta.status))
  simp only [entryEvents, opening_events _ a, opening_events _ b, same.pc, same.stack, raw, power]

private theorem exponentiation_public {base : BitVec 64} {s t : State}
    (a : Invocation base s) (b : Invocation base t) (same : SameEntry s t)
    (c d : Crypto.P256.ModPow.ARM64.Invocation (powerBase base))
    (ca : c.cpu = powerView base (powerEntry s)) (cb : d.cpu = powerView base (powerEntry t))
    (ea : Crypto.P256.ModPow.ARM64.exponentInput c.cpu = exponent)
    (eb : Crypto.P256.ModPow.ARM64.exponentInput d.cpu = exponent) : c.trace = d.trace := by
  obtain ⟨_, sa, ss, sEntry⟩ := a.enter_power
  obtain ⟨_, ta, ts, tEntry⟩ := b.enter_power
  have stack := sa.stack.trans ((congrArg (fun p => p - 160#64) same.stack).trans ta.stack.symm)
  have seededStack := ss.frame.stack.trans (stack.trans ts.frame.stack.symm)
  have seedInput := ss.frame.input.trans ((sa.input.trans (same.input.trans ta.input.symm)).trans ts.frame.input.symm)
  have seedPool := ss.frame.modulus.trans ((sa.modulus.trans ta.modulus.symm).trans ts.frame.modulus.symm)
  apply Crypto.P256.ModPow.ARM64.Invocation.public_trace
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ea.trans eb.symm⟩
  · simpa only [ca, cb, powerView, view_pc] using sEntry.pc.trans tEntry.pc.symm
  · simpa only [ca, cb, powerView, view_sp] using
      sEntry.frame.stack.trans (seededStack.trans tEntry.frame.stack.symm)
  · intro r member
    simp only [Crypto.P256.ModPow.ARM64.entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa only [ca, cb, powerView, view_reg] using sEntry.output.trans (seededStack.trans tEntry.output.symm)
    · simpa only [ca, cb, powerView, view_reg] using
        sEntry.input.trans ((congrArg (fun r => r + 64#64) seedInput).trans tEntry.input.symm)
    · simpa only [ca, cb, powerView, view_reg] using sEntry.exponent.trans tEntry.exponent.symm
    · simpa only [ca, cb, powerView, view_reg] using sEntry.modulus.trans (seedPool.trans tEntry.modulus.symm)
  · simpa only [ca, cb, powerView, view_reg] using sEntry.link.trans tEntry.link.symm

private theorem closing_public {base : BitVec 64} {s t sEnd tEnd : State}
    (a : ClosingReady base s sEnd) (b : ClosingReady base t tEnd)
    (stack : sEnd.sp = tEnd.sp) (ret : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents (callerLeave 64) sEnd = decodedEvents (callerLeave 64) tEnd := by
  rw [closing_trace _ a.aligned a.reads, closing_trace _ b.aligned b.reads]
  rw [show sEnd.mem.read64 (sEnd.sp + 64#64 + 8#64) = s.readReg64 .lr by simpa [BitVec.add_assoc] using a.link]
  rw [show tEnd.mem.read64 (tEnd.sp + 64#64 + 8#64) = t.readReg64 .lr by simpa [BitVec.add_assoc] using b.link]
  rw [a.pc, b.pc, stack, ret]

theorem Invocation.execute_pair {base : BitVec 64} {s t : State} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) :
    ∃ outS outT events, LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Result s outS a.inputPoint ∧ Result t outT b.inputPoint := by
  obtain ⟨p, cp, first, ra, ap, am, af, ac, ae, az⟩ := a.execute
  obtain ⟨q, cq, second, rb, bp, bm, bf, bc, be, bz⟩ := b.execute
  have work : SameWork p q := ⟨ap.pc.trans bp.pc.symm,
    ap.sp.trans ((congrArg (fun z => z - 160#64) same.stack).trans bp.sp.symm),
    ap.input.trans (same.input.trans bp.input.symm), ap.output.trans (same.output.trans bp.output.symm),
    ap.pool.trans bp.pool.symm⟩
  have trace : transcript s p cp.trace = transcript t q cq.trace := by
    unfold transcript
    rw [entry_public a b same, exponentiation_public a b same cp cq ac bc ae be,
      products_trace_public work ap.pc am bm,
      closing_public az bz (af.stack.trans (work.stack.trans bf.stack.symm)) same.ret]
  exact ⟨_, _, _, first, trace.symm ▸ second, ra, rb⟩

theorem transcript_bound (s t : State) {base : BitVec 64}
    (c : Crypto.P256.ModPow.ARM64.Invocation (powerBase base)) :
    (transcript s t c.trace).length ≤ 116670 := by
  have length (i : ProductIndex) (cpu : State) : (productEvents i cpu).length = 223 := by
    unfold productEvents
    simp only [List.length_append, List.length_cons, List.length_nil, decodedEvents_length]
    have all : ∀ j : ProductIndex, (arguments (product j)).length = 4 := by decide +kernel
    rw [all]
    rfl
  have root : ∀ cpu, (entryEvents cpu).length = 20 := by
    intro cpu
    simp only [entryEvents, powerEntryEvents, List.length_append, List.length_cons, List.length_nil, decodedEvents_length]
    rfl
  have close : (callerLeave 64).length = 8 := rfl
  simp only [transcript, allProductEvents, List.length_append, decodedEvents_length, root, length, close]
  have := c.trace_bound
  omega

end Crypto.P256.PointAffine.ARM64
