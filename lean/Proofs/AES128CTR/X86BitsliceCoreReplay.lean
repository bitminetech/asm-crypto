import Proofs.AES128CTR.X86BitsliceCore
import Proofs.AES128CTR.X86TransposeReplay
import Proofs.AES128CTR.X86PublicFragment

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord)

private def laneOp (write : Bool) : Fin 8 → Instr := if write then storeLane else loadLane

private theorem lane_data (a : Authority) (s : Cpu) (write : Bool) (indices : List (Fin 8)) (live : s.ms = none)
    (rights : ∀ i ∈ indices, DataPermitted a ⟨write, laneAddress (s.regs.get .rdi) i, 8⟩) :
    DataGrants a (indices.map (laneOp write)) s := by
  induction indices generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    have allowed := rights i List.mem_cons_self
    have access : ctrAccesses s (laneOp write i) = some [⟨write, laneAddress (s.regs.get .rdi) i, 8⟩] := by
      cases write <;> simp [laneOp, loadLane, storeLane, loadWord, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, laneAddress, BitVec.add_comm]
    have status : (step (laneOp write i) s).ms = none := by
      cases write
      · exact (congrArg Cpu.ms (load_lane_effect s i live)).trans live
      · exact (congrArg Cpu.ms (store_lane_effect s i live)).trans live
    have ptr : (step (laneOp write i) s).regs.get .rdi = s.regs.get .rdi := by
      cases write
      · change (step (loadLane i) s).regs.get .rdi = _
        rw [load_lane_effect _ _ live]
        exact Regs.get_set_ne _ _ _ _ ((by decide +kernel : ∀ j : Fin 8, transposeRegister j ≠ .rdi) i)
      · change (step (storeLane i) s).regs.get .rdi = _
        rw [store_lane_effect _ _ live]
    refine ⟨⟨_, access, ?_⟩, ih _ status ?_⟩
    · intro obs found
      obtain rfl := List.mem_singleton.mp found
      exact allowed
    · intro j yes
      rw [ptr]
      exact rights j (List.mem_cons_of_mem _ yes)

private def axisStart (after : Bool) : Nat := if after then 0x3ff else 0x2a
private def axisBody (after : Bool) : Nat := if after then 0x408 else 0x33
private def axisEnd (after : Bool) : Nat := if after then 0x54c else 0x177
private def axisTransform (after : Bool) : Cpu → Cpu := if after then afterTranspose else beforeTranspose

private def axisEvents (after : Bool) (s : Cpu) : List Crypto.X86_64.Event :=
  observations (testDirection after) s ++
    if (s.regs.get .rsi = 0#64) = (after = false) then []
    else observations (byteSequenceCode (!after) 12) (execute (testDirection after) s)

private def transposeEvents (s : Cpu) : List Crypto.X86_64.Event :=
  let bytes := beforeTranspose s
  let bits := execute (bitSequenceCode 8) bytes
  (axisEvents false s ++ observations (bitSequenceCode 8) bytes) ++ axisEvents true bits

def bitsliceCoreEvents (s : Cpu) : List Crypto.X86_64.Event :=
  let loaded := execute loadBitsliceArguments s
  (observations loadBitsliceArguments s ++ transposeEvents loaded) ++ observations storeBitsliceResult (transformBitslice loaded)

private theorem axis_shape (after : Bool) (s : Cpu) :
    axisTransform after s = if (s.regs.get .rsi = 0#64) = (after = false) then execute (testDirection after) s
      else execute (byteSequenceCode (!after) 12) (execute (testDirection after) s) := by
  cases after <;> by_cases forward : s.regs.get .rsi = 0#64 <;>
    simp [axisTransform, beforeTranspose, afterTranspose, forward]

set_option maxRecDepth 8192 in
theorem bitslice_core_fragments_checked :
    checkFragment .bitslice 8 loadBitsliceArguments = true ∧ checkFragment .bitslice 0x54c storeBitsliceResult = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem bitslice_axis_checked (after : Bool) : checkFragment .bitslice (axisStart after) (testDirection after) = true := by
  cases after <;> decide +kernel

structure TransposePermissions (base : Val) (a : Authority) : Prop where
  bits : ∀ ph : Fin 3, DataPermitted a ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩
  bytes : ∀ i : Fin 12, DataPermitted a ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩

set_option maxRecDepth 8192 in
private theorem axis_native (base : Val) (a : Authority) (s : Cpu) (after : Bool) (live : s.ms = none)
    (pc : s.rip = bitslicePC base (axisStart after)) (branches : BitsliceBranches base)
    (literals : BitsliceLiterals base s.mem) (perms : TransposePermissions base a)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (axisEvents after s) (axisTransform after s) ∧
      (axisTransform after s).rip = bitslicePC base (axisEnd after) ∧
      (axisTransform after s).ms = none ∧ (axisTransform after s).mem = s.mem ∧ (axisEvents after s).length ≤ 86 := by
  let tested := execute (testDirection after) s
  have jump : s.rip + 0x14d#64 = bitslicePC base (axisEnd after) := by
    rw [pc, bitslicePC, BitVec.add_assoc]
    cases after <;> rfl
  have dest : canonical (s.rip + 0x14d#64) = true := by
    rw [jump]
    cases after
    · exact branches.bitStart
    · exact branches.storeStart
  obtain ⟨cursor, _, memory, active⟩ := direction_test_effect s after live dest
  have granted : DataGrants a (testDirection after) s := by
    cases after <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have front := fragment_observed (bitslice_axis_checked after) (pc.trans (bitslice_at base _))
    code entry granted active
  have first : (testDirection after).length = 2 := by cases after <;> rfl
  rw [axis_shape]
  by_cases skip : (s.regs.get .rsi = 0#64) = (after = false)
  · rw [if_pos skip]
    rw [axisEvents, if_pos skip, List.append_nil]
    exact ⟨front, by rw [show tested.rip = _ from cursor, if_pos skip, jump], active, memory,
      by simp only [observations_length, first]; decide⟩
  · rw [if_neg skip]
    have body : tested.rip = bitslicePC base (axisBody after) := by
      rw [show tested.rip = _ from cursor, if_neg skip, pc, bitslicePC, BitVec.add_assoc]
      cases after <;> rfl
    have atBytes : tested.rip = bitslicePC base (if !after then 0x33 else 0x408) := by cases after <;> exact body
    have masks (i : Fin 12) : tested.mem.readSize .q (base + BitVec.ofNat 64 (byteMaskOffset i)) = (byteSwapAt i).mask := by
      rw [memory]
      exact literals.bytes i
    obtain ⟨back, tailSize⟩ := byte_sequence_observed base a tested (!after) 12 (by decide) active atBytes perms.bytes
      masks (front.keeps_code entry code) entry
    obtain ⟨_, _, data, pos, status⟩ := byte_sequence_effect tested base (!after) 12 (by decide) active atBytes masks
    rw [axisEvents, if_neg skip]
    refine ⟨front.append back, ?_, status, data.trans memory, ?_⟩
    · rw [pos, body, bitslicePC, BitVec.add_assoc]
      cases after <;> rfl
    · rw [List.length_append, observations_length (testDirection after), first, tailSize]

attribute [local irreducible] transformBitslice executeBitsliceCore

set_option maxRecDepth 8192 in
private theorem transform_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = bitslicePC base 0x2a) (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (perms : TransposePermissions base a) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (transposeEvents s) (transformBitslice s) ∧
      (transformBitslice s).rip = bitslicePC base 0x54c ∧
      (transformBitslice s).ms = none ∧ (transposeEvents s).length ≤ 340 := by
  let before := beforeTranspose s
  let middle := execute (bitSequenceCode 8) before
  obtain ⟨front, cursor, active, memory, headSize⟩ := axis_native base a s false live pc branches literals perms code entry
  have start : before.rip = bitslicePC base 0x177 := cursor
  have masks (ph : Fin 3) : before.mem.readSize .q (base + BitVec.ofNat 64 (bitMaskOffset ph)) = swapMask ph := by
    rw [show before.mem = _ from memory]
    exact literals.bits ph
  obtain ⟨ran, coreSize⟩ := bit_sequence_observed base a before 8 (by decide) active start perms.bits masks
    (front.keeps_code entry code) entry
  obtain ⟨_, _, bitMem, bitPC, bitLive⟩ := bit_sequence_effect before base 8 (by decide) active start masks
  have atAfter : middle.rip = bitslicePC base 0x3ff := by rw [show middle.rip = _ from bitPC, start, bitslicePC, BitVec.add_assoc]; rfl
  have allMasks : BitsliceLiterals base middle.mem := by rw [show middle.mem = _ from bitMem, show before.mem = _ from memory]; exact literals
  have through := front.append ran
  obtain ⟨back, pos, status, _, tailSize⟩ := axis_native base a middle true bitLive atAfter branches allMasks perms
    (through.keeps_code entry code) entry
  have decoder : CtrNativeRun base a middle (axisEvents true middle) (transformBitslice s) := by
    simpa only [transformBitslice, middle, before, axisTransform, if_true] using back
  have finalPC : (transformBitslice s).rip = bitslicePC base 0x54c := by
    simpa only [transformBitslice, middle, before, axisTransform, axisEnd, if_true] using pos
  have finalLive : (transformBitslice s).ms = none := by
    simpa only [transformBitslice, middle, before, axisTransform, if_true] using status
  refine ⟨through.append decoder, finalPC, finalLive, ?_⟩
  simp only [transposeEvents, List.length_append]
  change (axisEvents false s).length + (observations (bitSequenceCode 8) before).length + (axisEvents true middle).length ≤ _
  omega

set_option maxRecDepth 8192 in
theorem bitslice_core_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = bitslicePC base 8) (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (perms : TransposePermissions base a)
    (reads : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rdi) i, 8⟩)
    (direction : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩)
    (writes : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (bitsliceCoreEvents s) (executeBitsliceCore s) ∧ (bitsliceCoreEvents s).length ≤ 358 := by
  let loaded := execute loadBitsliceArguments s
  let packed := transformBitslice loaded
  obtain ⟨_, regs, memory, cursor, active, _⟩ := load_bitslice_arguments_effect s live
  have start : loaded.rip = bitslicePC base 0x2a := by rw [show loaded.rip = _ from cursor, pc, bitslicePC, BitVec.add_assoc]; rfl
  have grant : DataGrants a loadBitsliceArguments s := by
    apply (data_grants_append a loadLanes [loadDirection] s).mpr
    refine ⟨lane_data a s false (List.finRange 8) live (fun i _ => reads i), ?_⟩
    have mode := (load_lanes_effect s live).2.1 .rsi (by decide +kernel)
    exact ⟨⟨[⟨false, s.regs.get .rsi, 8⟩], by
      simp [loadDirection, loadWord, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, mode],
      fun ev present => (List.mem_singleton.mp present).symm ▸ direction⟩, trivial⟩
  have opened := fragment_observed bitslice_core_fragments_checked.1 (pc.trans (bitslice_at base _))
    code entry grant active
  have masks : BitsliceLiterals base loaded.mem := by rw [show loaded.mem = _ from memory]; exact literals
  obtain ⟨transposed, atStore, running, bodySize⟩ := transform_native base a loaded active start branches masks perms
    (opened.keeps_code entry code) entry
  have through := opened.append transposed
  have effect := transform_bitslice_effect loaded base active start branches masks
  have untouched : ∀ i : Fin 8, GPR.rdi ≠ transposeRegister i := by decide +kernel
  have pointer : packed.regs.get .rdi = s.regs.get .rdi := (effect.2.1 _ (by decide) untouched).trans (regs _ (by decide) untouched)
  have granted (i : Fin 8) : DataPermitted a ⟨true, laneAddress (packed.regs.get .rdi) i, 8⟩ := by rw [pointer]; exact writes i
  have storeLive := (store_bitslice_result_effect packed running).2.2.2.1
  have storeGrants : DataGrants a storeBitsliceResult packed := by
    apply (data_grants_append a storeLanes [clearBitsliceStatus] packed).mpr
    exact ⟨lane_data a packed true (List.finRange 8) running (fun i _ => granted i), ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  have stored := fragment_observed bitslice_core_fragments_checked.2 (atStore.trans (bitslice_at base _))
    (through.keeps_code entry code) entry storeGrants storeLive
  have result : CtrNativeRun base a packed (observations storeBitsliceResult packed) (executeBitsliceCore s) := by
    simpa only [executeBitsliceCore, packed, loaded] using stored
  refine ⟨through.append result, ?_⟩
  simp only [bitsliceCoreEvents, List.length_append, observations_length,
    show loadBitsliceArguments.length = 9 by decide +kernel, show storeBitsliceResult.length = 9 by decide +kernel]
  change 9 + (transposeEvents loaded).length + 9 ≤ _
  omega

theorem bitslice_core_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = bitslicePC base 8) (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (perms : TransposePermissions base a)
    (reads : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rdi) i, 8⟩)
    (direction : DataPermitted a ⟨false, s.regs.get .rsi, 8⟩)
    (writes : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeBitsliceCore s) ∧ events.length ≤ 358 :=
  ⟨_, bitslice_core_observed base a s live pc branches literals perms reads direction writes code entry⟩

def bitslicePublicRegisters : List GPR := [.rsp, .rdi, .rsi]

private theorem transpose_public_registers {s t outS outT : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (pc : outS.rip = outT.rip) (left : BitslicePreserved s outS) (right : BitslicePreserved t outT) :
    PublicRegisters bitslicePublicRegisters outS outT := by
  refine ⟨pc, ?_⟩
  intro r member
  have checked : r ≠ .rax ∧ ∀ i : Fin 8, r ≠ transposeRegister i := by
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide +kernel
  rw [left r checked.1 checked.2, right r checked.1 checked.2]
  exact same.values r member

private theorem direction_public (after : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (testDirection after) s = observations (testDirection after) t := by
  unfold testDirection
  simp only [observations, step_test_reg_reg .q .rsi .rsi liveS, step_test_reg_reg .q .rsi .rsi liveT]
  cases after <;> simp [pc, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 8192 in
private theorem axis_public (after : Bool) (base : Val) {s t : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = bitslicePC base (axisStart after))
    (branches : BitsliceBranches base) (literalsS : BitsliceLiterals base s.mem) (literalsT : BitsliceLiterals base t.mem) :
    axisEvents after s = axisEvents after t := by
  have atAxis (u : Cpu) (position : u.rip = bitslicePC base (axisStart after)) :
      canonical (u.rip + 0x14d#64) = true := by
    rw [position, bitslicePC, BitVec.add_assoc]
    cases after
    · exact branches.bitStart
    · exact branches.storeStart
  obtain ⟨cursorS, _, memoryS, activeS⟩ := direction_test_effect s after liveS (atAxis s pc)
  obtain ⟨cursorT, _, memoryT, activeT⟩ := direction_test_effect t after liveT (atAxis t (same.pc.symm.trans pc))
  have mode := same.values .rsi (by simp [bitslicePublicRegisters])
  have first := direction_public after same.pc liveS liveT
  by_cases skipS : (s.regs.get .rsi = 0#64) = (after = false)
  · have skipT : (t.regs.get .rsi = 0#64) = (after = false) := by rw [← mode]; exact skipS
    simp only [axisEvents, if_pos skipS, if_pos skipT, first]
  · have skipT : ¬((t.regs.get .rsi = 0#64) = (after = false)) := by rw [← mode]; exact skipS
    have pos (u : Cpu) (origin : u.rip = bitslicePC base (axisStart after))
        (cursor : (execute (testDirection after) u).rip = u.rip + 9#64) :
        (execute (testDirection after) u).rip = bitslicePC base (if !after then 0x33 else 0x408) := by
      rw [cursor, origin, bitslicePC, BitVec.add_assoc]
      cases after <;> rfl
    have atS := pos s pc (by simpa only [if_neg skipS] using cursorS)
    have atT := pos t (same.pc.symm.trans pc) (by simpa only [if_neg skipT] using cursorT)
    have validS : (execute (byteSequenceCode (!after) 12) (execute (testDirection after) s)).ms = none :=
      (byte_sequence_effect _ base _ 12 (by decide) activeS atS (by rw [memoryS]; exact literalsS.bytes)).2.2.2.2
    have validT : (execute (byteSequenceCode (!after) 12) (execute (testDirection after) t)).ms = none :=
      (byte_sequence_effect _ base _ 12 (by decide) activeT atT (by rw [memoryT]; exact literalsT.bytes)).2.2.2.2
    have publicTest : PublicRegisters [] (execute (testDirection after) s) (execute (testDirection after) t) :=
      ⟨atS.trans atT.symm, fun _ => False.elim ∘ List.not_mem_nil⟩
    have bytes := (public_fragment publicTest (ops := byteSequenceCode (!after) 12)
      (by cases after <;> decide +kernel) validS validT).1
    simp only [axisEvents, if_neg skipS, if_neg skipT, first, bytes]

set_option maxRecDepth 8192 in
private theorem transpose_public (base : Val) {s t : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = bitslicePC base 0x2a) (branches : BitsliceBranches base)
    (literalsS : BitsliceLiterals base s.mem) (literalsT : BitsliceLiterals base t.mem) :
    transposeEvents s = transposeEvents t := by
  have pcT := same.pc.symm.trans pc
  have prefixTrace := axis_public false base same liveS liveT pc branches literalsS literalsT
  obtain ⟨_, savedS, memS, pcS, runningS⟩ := before_transpose_effect s base liveS pc branches literalsS
  obtain ⟨_, savedT, memT, pcT', runningT⟩ := before_transpose_effect t base liveT pcT branches literalsT
  have before := transpose_public_registers same (pcS.trans pcT'.symm) savedS savedT
  obtain ⟨_, bitRegsS, bitMemS, bitPCs, bitLiveS⟩ := bit_sequence_effect (beforeTranspose s) base 8 (by decide)
    runningS pcS (by rw [memS]; exact literalsS.bits)
  obtain ⟨_, bitRegsT, bitMemT, bitPCt, bitLiveT⟩ := bit_sequence_effect (beforeTranspose t) base 8 (by decide)
    runningT pcT' (by rw [memT]; exact literalsT.bits)
  have body := (public_fragment (before.restrict (List.nil_subset _)) (ops := bitSequenceCode 8)
    (by decide +kernel) bitLiveS bitLiveT)
  have next := transpose_public_registers before body.2.pc bitRegsS bitRegsT
  have atBits : (execute (bitSequenceCode 8) (beforeTranspose s)).rip = bitslicePC base (axisStart true) := by
    rw [bitPCs, pcS, bitslicePC, BitVec.add_assoc]
    rfl
  have endTrace := axis_public true base next bitLiveS bitLiveT atBits branches
    (by rw [bitMemS, memS]; exact literalsS) (by rw [bitMemT, memT]; exact literalsT)
  exact congrArg₂ List.append (congrArg₂ List.append prefixTrace body.1) endTrace

set_option maxRecDepth 8192 in
theorem bitslice_core_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = bitslicePC base 8) (branches : BitsliceBranches base)
    (literalsS : BitsliceLiterals base s.mem) (literalsT : BitsliceLiterals base t.mem)
    (direction : s.mem.readSize .q (s.regs.get .rsi) = t.mem.readSize .q (t.regs.get .rsi)) :
    bitsliceCoreEvents s = bitsliceCoreEvents t := by
  let left := execute loadBitsliceArguments s
  let right := execute loadBitsliceArguments t
  obtain ⟨_, regsS, memS, startS, activeS, modeS⟩ := load_bitslice_arguments_effect s liveS
  obtain ⟨_, regsT, memT, startT, activeT, modeT⟩ := load_bitslice_arguments_effect t liveT
  have start : left.rip = bitslicePC base 0x2a := by rw [startS, pc, bitslicePC, BitVec.add_assoc]; rfl
  obtain ⟨head, next⟩ := public_fragment same (ops := loadLanes) (by decide +kernel)
    (load_lanes_effect s liveS).2.2.2.2 (load_lanes_effect t liveT).2.2.2.2
  have address := public_accesses next loadDirection (operation_checked (by decide +kernel)) (by decide +kernel)
  have inputTrace : observations loadBitsliceArguments s = observations loadBitsliceArguments t := by
    rw [loadBitsliceArguments, observations_append, observations_append, head]
    congr 1
    simp only [observations, next.pc, address]
  have publicInputs : PublicRegisters bitslicePublicRegisters left right := by
    refine ⟨startS.trans ((congrArg (· + 34#64) same.pc).trans startT.symm), ?_⟩
    intro r member
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (regsS .rsp (by decide) (by decide +kernel)).trans
        ((same.values .rsp (by simp [bitslicePublicRegisters])).trans (regsT .rsp (by decide) (by decide +kernel)).symm)
    · exact (regsS .rdi (by decide) (by decide +kernel)).trans
        ((same.values .rdi (by simp [bitslicePublicRegisters])).trans (regsT .rdi (by decide) (by decide +kernel)).symm)
    · exact modeS.trans (direction.trans modeT.symm)
  have masksS : BitsliceLiterals base left.mem := by rw [memS]; exact literalsS
  have masksT : BitsliceLiterals base right.mem := by rw [memT]; exact literalsT
  have middle := transpose_public base publicInputs activeS activeT start branches masksS masksT
  obtain ⟨_, keepS, _, outS, runningS⟩ := transform_bitslice_effect left base activeS start branches masksS
  obtain ⟨_, keepT, _, outT, runningT⟩ := transform_bitslice_effect right base activeT (publicInputs.pc.symm.trans start) branches masksT
  have stable := transpose_public_registers publicInputs (outS.trans outT.symm) keepS keepT
  have tail := (public_fragment stable (ops := storeBitsliceResult) (by decide +kernel)
    (store_bitslice_result_effect _ runningS).2.2.2.1 (store_bitslice_result_effect _ runningT).2.2.2.1).1
  exact congrArg₂ List.append (congrArg₂ List.append inputTrace middle) tail

end Crypto.AES128CTR.X86_64
