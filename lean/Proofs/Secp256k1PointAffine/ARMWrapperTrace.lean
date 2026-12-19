import Proofs.Secp256k1PointAffine.ARMResult
import Proofs.Secp256k1PointAffine.ARMProductTrace

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length frameEnterEvents
  enteredState enter_code save_code_events)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave subImm emptyEvents nextEvent reserveLocals enter_caller)
open Crypto.Secp256k1.ModPow.ARM64 (PublicFlow fixedRegisters checkedFlow operations paired_flow)
open Crypto.BlsFp12Mul.ARM64 (view_pc view_sp view_reg)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

structure SameEntry (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  ret : s.readReg64 .lr = t.readReg64 .lr

private theorem save_events (s : State) : decodedEvents savePointers s = emptyEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [savePointers, move, emptyEvents, nextEvent,
    decodedEvents, instructionObservation, Crypto.ARM64.Imported.dataAccesses,
    Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.setPC,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

private def opening (pc sp : BitVec 64) : List InstructionObservation :=
  let dst := sp - 48
  let last := dst - 96
  [⟨pc, pc + 4, sp, dst, [⟨true, dst, 8⟩, ⟨true, dst + 8, 8⟩]⟩,
   ⟨pc + 4, pc + 8, dst, dst, []⟩,
   ⟨pc + 8, pc + 12, dst, dst, [⟨true, dst + 16, 8⟩, ⟨true, dst + 24, 8⟩]⟩,
   ⟨pc + 12, pc + 16, dst, dst, [⟨true, dst + 32, 8⟩, ⟨true, dst + 40, 8⟩]⟩,
   ⟨pc + 16, pc + 20, dst, last, []⟩]

private theorem enter_events (s : State)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 48#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 6, s.mem.canWrite (s.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents enter s = opening s.pc s.sp := by
  have w0 : s.mem.canWrite (s.sp - 48#64) 8 = true := by simpa using canWrite ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true := canWrite ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp - 48#64 + 16#64) 8 = true := canWrite ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp - 48#64 + 24#64) 8 = true := canWrite ⟨3, by decide⟩
  have w4 : s.mem.canWrite (s.sp - 48#64 + 32#64) 8 = true := canWrite ⟨4, by decide⟩
  have w5 : s.mem.canWrite (s.sp - 48#64 + 40#64) 8 = true := canWrite ⟨5, by decide⟩
  have oldAligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have addr (off : BitVec 64) : s.sp - 48#64 + off = s.sp + (18446744073709551568#64 + off) := by
    bv_omega
  have base : s.sp - 48#64 = s.sp + 18446744073709551568#64 := by bv_omega
  rw [base] at frameAligned w0
  rw [addr, show 18446744073709551568#64 + 8#64 = 18446744073709551576#64 by decide +kernel] at w1
  rw [addr, show 18446744073709551568#64 + 16#64 = 18446744073709551584#64 by decide +kernel] at w2
  rw [addr, show 18446744073709551568#64 + 24#64 = 18446744073709551592#64 by decide +kernel] at w3
  rw [addr, show 18446744073709551568#64 + 32#64 = 18446744073709551600#64 by decide +kernel] at w4
  rw [addr, show 18446744073709551568#64 + 40#64 = 18446744073709551608#64 by decide +kernel] at w5
  simp (config := { decide := true, maxDischargeDepth := 64 }) [decodedEvents, enter,
    opening, Crypto.ARM64.Imported.addWithCarry64_sub, instructionObservation, Crypto.ARM64.Imported.dataAccesses,
    Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.State.setMem, Arm64.RegFile.write, Arm64.RegFile.read, Arm64.State.spAligned,
    oldAligned, frameAligned, BitVec.add_assoc, BitVec.sub_eq_add_neg, Crypto.ARM64.Imported.addWithCarry64_add,
    Arm64.Reg.x29, Arm64.Reg.lr, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
    Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28,
    w0, w1, w2, w3, w4, w5]
  change (Arm64.AddWithCarry64 (s.sp + 18446744073709551568#64) (~~~(96#64)) true).1 = _
  rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  bv_omega

private theorem opening_events {base : BitVec 64} (s : State) (c : Invocation base s) :
    decodedEvents (enter ++ savePointers) s =
      opening s.pc s.sp ++ emptyEvents (s.pc + 20) (s.sp - 144) 3 := by
  have aligned : s.spAligned = true := by
    simpa [Arm64.State.spAligned] using Crypto.Secp256k1.ModPow.ARM64.mask_aligned s.sp c.stackAlignment
  have space := Crypto.HMACSHA256.stackRegion_aligned s.sp 48 c.stackAlignment (by decide)
    (by have := c.stackAvailable; omega)
  have frame := Crypto.Secp256k1.ModPow.ARM64.mask_aligned _ space
  rw [decodedEvents_append, enter_effect _ aligned frame c.save_writes, save_events,
    enter_events _ aligned frame c.save_writes]
  change opening s.pc s.sp ++ emptyEvents (s.pc + 16#64 + 4#64) (s.sp - 48#64 - 96#64) 3 = _
  rw [BitVec.add_assoc, BitVec.sub_sub]
  rfl

private def seedFlow : PublicFlow := fixedRegisters [] initializeOne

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
  have branch := call_observation_public 84#64 pc' sp'
  have regs := paired.1
  rw [checked.1] at regs
  unfold powerEntryEvents
  exact congrArg₂ List.append regs (congrArg List.singleton branch)

private theorem entry_public {base : BitVec 64} {s t : State} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) : entryEvents s = entryEvents t := by
  obtain ⟨_, sa, ss, _⟩ := a.enter_power
  obtain ⟨_, ta, ts, _⟩ := b.enter_power
  have pc := sa.pc.trans ta.pc.symm
  have stack := sa.stack.trans ((congrArg (fun p => p - 144#64) same.stack).trans ta.stack.symm)
  have raw := seed_public pc stack (ss.live.trans sa.status) (ts.live.trans ta.status)
  have powerPC := ss.pc.trans ((congrArg (fun p => p + 12#64) pc).trans ts.pc.symm)
  have powerSP := ss.frame.stack.trans (stack.trans ts.frame.stack.symm)
  have power := power_arguments_public powerPC powerSP
    ((prepare_power _).live.trans (ss.live.trans sa.status)) ((prepare_power _).live.trans (ts.live.trans ta.status))
  simp only [entryEvents, opening_events _ a, opening_events _ b, same.pc, same.stack, raw, power]

private theorem exponentiation_public {base : BitVec 64} {s t : State}
    (a : Invocation base s) (b : Invocation base t) (same : SameEntry s t)
    (c d : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base))
    (ca : c.cpu = powerView base (powerEntry s)) (cb : d.cpu = powerView base (powerEntry t))
    (ea : Crypto.Secp256k1.ModPow.ARM64.exponentInput c.cpu = exponent)
    (eb : Crypto.Secp256k1.ModPow.ARM64.exponentInput d.cpu = exponent) : c.trace = d.trace := by
  obtain ⟨_, sa, ss, sEntry⟩ := a.enter_power
  obtain ⟨_, ta, ts, tEntry⟩ := b.enter_power
  have stack := sa.stack.trans ((congrArg (fun p => p - 144#64) same.stack).trans ta.stack.symm)
  have seededStack := ss.frame.stack.trans (stack.trans ts.frame.stack.symm)
  have seedInput := ss.frame.input.trans ((sa.input.trans (same.input.trans ta.input.symm)).trans ts.frame.input.symm)
  have seedPool := ss.frame.modulus.trans ((sa.modulus.trans ta.modulus.symm).trans ts.frame.modulus.symm)
  apply Crypto.Secp256k1.ModPow.ARM64.Invocation.public_trace
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ea.trans eb.symm⟩
  · simpa only [ca, cb, powerView, view_pc] using sEntry.pc.trans tEntry.pc.symm
  · simpa only [ca, cb, powerView, view_sp] using
      sEntry.frame.stack.trans (seededStack.trans tEntry.frame.stack.symm)
  · intro r member
    simp only [Crypto.Secp256k1.ModPow.ARM64.entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa only [ca, cb, powerView, view_reg] using
        sEntry.input.trans ((congrArg (fun r => r + 64#64) seedInput).trans tEntry.input.symm)
    · simpa only [ca, cb, powerView, view_reg] using sEntry.exponent.trans tEntry.exponent.symm
    · simpa only [ca, cb, powerView, view_reg] using sEntry.modulus.trans (seedPool.trans tEntry.modulus.symm)
    · simpa only [ca, cb, powerView, view_reg] using sEntry.output.trans (seededStack.trans tEntry.output.symm)
  · simpa only [ca, cb, powerView, view_reg] using sEntry.link.trans tEntry.link.symm

private theorem closing_public {base : BitVec 64} {s t sEnd tEnd : State}
    (a : ClosingReady base s sEnd) (b : ClosingReady base t tEnd)
    (stack : sEnd.sp = tEnd.sp) (ret : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents leave sEnd = decodedEvents leave tEnd := by
  rw [closing_trace _ a.aligned a.reads, closing_trace _ b.aligned b.reads]
  rw [show sEnd.mem.read64 (sEnd.sp + 96#64 + 8#64) = s.readReg64 .lr by simpa [BitVec.add_assoc] using a.link]
  rw [show tEnd.mem.read64 (tEnd.sp + 96#64 + 8#64) = t.readReg64 .lr by simpa [BitVec.add_assoc] using b.link]
  rw [a.pc, b.pc, stack, ret]

theorem Invocation.execute_pair_transcript {base : BitVec 64} {s t : State} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) :
    ∃ outS outT events, LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Result s outS a.inputPoint ∧ Result t outT b.inputPoint ∧
      ∃ (mid : State) (power : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base)),
        events = transcript s mid power.trace := by
  obtain ⟨p, cp, first, ra, ap, am, af, ac, ae, az⟩ := a.execute
  obtain ⟨q, cq, second, rb, bp, bm, bf, bc, be, bz⟩ := b.execute
  have work : SameWork p q := ⟨ap.pc.trans bp.pc.symm,
    ap.sp.trans ((congrArg (fun z => z - 144#64) same.stack).trans bp.sp.symm),
    ap.input.trans (same.input.trans bp.input.symm), ap.output.trans (same.output.trans bp.output.symm),
    ap.pool.trans bp.pool.symm⟩
  have trace : transcript s p cp.trace = transcript t q cq.trace := by
    unfold transcript
    rw [entry_public a b same, exponentiation_public a b same cp cq ac bc ae be,
      products_trace_public work ap.pc am bm,
      closing_public az bz (af.stack.trans (work.stack.trans bf.stack.symm)) same.ret]
  exact ⟨_, _, _, first, trace.symm ▸ second, ra, rb, _,cp,rfl⟩

theorem Invocation.execute_pair {base : BitVec 64} {s t : State} (a : Invocation base s) (b : Invocation base t)
    (same : SameEntry s t) :
    ∃ outS outT events, LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Result s outS a.inputPoint ∧ Result t outT b.inputPoint := by
  obtain ⟨l,r,ev,p₀,q₀,rl,rr,_⟩ := a.execute_pair_transcript b same
  exact ⟨l,r,ev,p₀,q₀,rl,rr⟩

theorem transcript_bound (s t : State) {base : BitVec 64}
    (c : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase base)) :
    (transcript s t c.trace).length ≤ 121067 := by
  have length (i : ProductIndex) (cpu : State) : (productEvents i cpu).length = 229 := by
    unfold productEvents
    simp only [List.length_append, List.length_cons, List.length_nil, decodedEvents_length]
    have all : ∀ j : ProductIndex, (arguments (product j)).length = 4 := by decide +kernel
    rw [all]
    rfl
  have root : ∀ cpu, (entryEvents cpu).length = 16 := by
    intro cpu
    simp only [entryEvents, powerEntryEvents, List.length_append, List.length_cons, List.length_nil, decodedEvents_length]
    rfl
  have close : leave.length = 5 := rfl
  simp only [transcript, allProductEvents, List.length_append, decodedEvents_length, root, length, close]
  have := c.trace_bound
  omega

end Crypto.Secp256k1.PointAffine.ARM64
