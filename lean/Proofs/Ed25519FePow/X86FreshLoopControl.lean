import Proofs.Ed25519FePow.X86FreshValues

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted loaded move move_effect data_grants_append)
open Crypto.X25519.Invert.X86_64 (countMove count_effect selectLimb select_limb_effect shiftByCL testLowBit shift_data test_data decrement)
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def probeCode := powerProbeLoad ++ [powerShift] ++ powerProbeTest

private theorem probeLimbPosition (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let mid := step powerLimbSelect (step (move .rax .r12) s)
    mid.regs.get .r13 + mid.regs.get .rax * 8#64 = powerLimbAddress s i.val := by
  let a := step (move .rax .r12) s
  let b := step powerLimbSelect a
  have hA := move_effect s .rax .r12 live
  have awake : a.ms = none := (congrArg Cpu.ms hA).trans live
  have word := (select_limb_effect a awake).1
  have w : b.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    rw [show b.regs.get .rax = _ from word, show a.regs.get .rax = _ from
      (by rw [show a = _ from hA, Regs.get_set_same, index])]
    apply BitVec.eq_of_toNat_eq
    have fit : i.val < 2^64 := by have := i.isLt; omega
    have fitLimb : i.val / 64 < 2^64 := by omega
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitLimb]
  have reg13 : b.regs.get .r13 = s.regs.get .r13 := by
    simp (config := {decide := true}) [b, powerLimbSelect, step, Cpu.stopped, awake, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne]
    rw [show a = _ from hA, Regs.get_set_ne _ _ _ _ (by decide)]
  change b.regs.get .r13 + b.regs.get .rax * 8#64 = _
  rw [reg13, w, ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  rfl

private theorem probe_data {base : Val} (c : Call base) (s : Cpu) (i : Fin 255)
    (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : s.regs.get .r13 = (exponentArea c.cpu).base) : DataGrants c.auth probeCode s := by
  let mid := step powerLimbSelect (step (move .rax .r12) s)
  have address : mid.regs.get .r13 + mid.regs.get .rax * 8#64 = powerLimbAddress s i.val :=
    probeLimbPosition s i live index
  have read : DataPermitted c.auth ⟨false, powerLimbAddress s i.val, 8⟩ := by
    intro p seen
    obtain ⟨j, within, rfl⟩ := seen
    change j < 8 at within
    change _ ∧ c.auth.readable _
    unfold powerLimbAddress
    rw [table, BitVec.add_assoc, ← BitVec.ofNat_add]
    have bound := i.isLt
    have inTable : 8 * (i.val / 64) + j < (exponentArea c.cpu).bytes := by
      change 8 * (i.val / 64) + j < 32
      omega
    have there := caller_region_contains_offset _ c.exponentValid _ inTable
    exact ⟨c.dataPC _ (.inl (.inr (.inr (.inr (.inr there))))), c.exponentRead _ there⟩
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨false, powerLimbAddress s i.val, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · change Crypto.Poly1305.X86_64.localAccesses mid powerLimbLoad = _
    change some ([⟨false, powerLimbEA.addr mid (mid.rip + 5#64), 8⟩] : List Crypto.ARM64.Imported.DataAccess) = _
    rw [show powerLimbEA.addr mid (mid.rip + 5#64) = powerLimbAddress s i.val from by
      simpa [powerLimbEA, Ea.addr, Ea.offset, Scale.toVal] using address]
  · intro a hit
    obtain rfl := List.mem_singleton.mp hit
    exact read

theorem probe_observed {base : Val} (c : Call base) (s : Cpu) (i : Fin 255) (e : Nat)
    (pc : s.rip = base + 116#64) (live : s.ms = none) (text : loaded instructions base s)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : s.regs.get .r13 = (exponentArea c.cpu).base)
    (word : s.mem.readSize .q (powerLimbAddress s i.val) = exponentWord e (i.val / 64)) :
    LinkedReplay base c.auth s (publicEvents probeCode s) (powerProbe s) := by
  have target : canonical (s.rip + 42#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.wrapCanonical 158 (by decide +kernel)
  exact fragment_observed (off := 116) (ops := probeCode) (by decide +kernel) pc text c.wrapperCode
    (probe_data c s i live index table) (probe_effect s i e live index word target).2.1

theorem probe_path {base : Val} (c : Call base) (s : Cpu) (i : Fin 255) (e : Nat)
    (pc : s.rip = base + 116#64) (live : s.ms = none) (text : loaded instructions base s)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (table : s.regs.get .r13 = (exponentArea c.cpu).base)
    (word : s.mem.readSize .q (powerLimbAddress s i.val) = exponentWord e (i.val / 64)) :
    Path base c.auth s (powerProbe s) :=
  ⟨_, probe_observed c s i e pc live text index table word⟩

theorem latch_observed {base : Val} (c : Call base) (s : Cpu) (i : Fin 255)
    (pc : s.rip = base + 198#64) (live : s.ms = none) (text : loaded instructions base s)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    LinkedReplay base c.auth s (publicEvents powerLatchCode s) (execute powerLatchCode s) := by
  have target : canonical (s.rip - 102#64) = true := by
    rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact c.wrapCanonical 96 (by decide +kernel)
  exact fragment_observed (off := 198) (by decide +kernel) pc text c.wrapperCode
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ (latch_effect s i live count target).2.2.2

theorem latch_path {base : Val} (c : Call base) (s : Cpu) (i : Fin 255)
    (pc : s.rip = base + 198#64) (live : s.ms = none) (text : loaded instructions base s)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    Path base c.auth s (execute powerLatchCode s) :=
  ⟨_, latch_observed c s i pc live text count⟩

theorem productJoin_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 42#64) = true) :
    step powerProductJoin s = {s with rip := s.rip + 42#64} := by
  simp [powerProductJoin, step, Cpu.stopped, live, Cpu.setRipChecked, BitVec.add_assoc, target]

theorem productJoin_observed {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 156#64) (live : s.ms = none) (text : loaded instructions base s) :
    LinkedReplay base c.auth s (publicEvents [powerProductJoin] s) (step powerProductJoin s) := by
  have target : canonical (s.rip + 42#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact c.wrapCanonical 198 (by decide +kernel)
  have finish := congrArg Cpu.ms (productJoin_effect s live target)
  exact fragment_observed (off := 156) (ops := [powerProductJoin]) (by decide +kernel)
    pc text c.wrapperCode ⟨⟨[], rfl, by simp⟩, trivial⟩ (finish.trans live)

theorem productJoin_path {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 156#64) (live : s.ms = none) (text : loaded instructions base s) :
    Path base c.auth s (step powerProductJoin s) :=
  ⟨_, productJoin_observed c s pc live text⟩

theorem transfer_from_grants {a : Authority} (s : Cpu) (srcReg : GPR) (src dst : Val) (dstReg : GPR) (loadLen len : Nat)
    (other : dstReg ≠ .rax) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get srcReg + src, 8⟩)
    (write : DataPermitted a ⟨true, s.regs.get dstReg + dst, 8⟩) :
    DataGrants a (transferWordFrom srcReg src dst dstReg loadLen len) s := by
  let first : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some srcReg, disp := src}), loadLen⟩
  have unchanged : (step first s).regs.get dstReg = s.regs.get dstReg := by
    dsimp only [first]
    rw [step_mov_reg_mem _ _ _ live rfl, Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  refine ⟨⟨[⟨false, s.regs.get srcReg + src, 8⟩], ?_, ?_⟩,
    ⟨[⟨true, s.regs.get dstReg + dst, 8⟩], ?_, ?_⟩, trivial⟩
  · simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro a inside
    obtain rfl := List.mem_singleton.mp inside
    exact read
  · change Crypto.Poly1305.X86_64.localAccesses (step first s)
      ⟨.mov .q (.mem {base := some dstReg, disp := dst}) (.reg .rax), len⟩ = _
    simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, unchanged]
  · intro a inside
    obtain rfl := List.mem_singleton.mp inside
    exact write

private theorem transfer_local_grants {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) (src dst : Nat)
    (srcFits : 80 + src + 8 ≤ 232) (dstFits : 80 + dst + 8 ≤ 232) :
    DataGrants c.auth (transferWord (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst) .rsp 5) s := by
  apply transfer_from_grants _ _ _ _ _ _ _ (by decide) live <;> rw [stack, localStack, BitVec.add_assoc]
  · change DataPermitted c.auth ⟨false, (stackArea c.cpu).base + (BitVec.ofNat 64 80 + BitVec.ofNat 64 src), 8⟩
    rw [← BitVec.ofNat_add]
    exact c.stackData false (80 + src) 8 srcFits
  · change DataPermitted c.auth ⟨true, (stackArea c.cpu).base + (BitVec.ofNat 64 80 + BitVec.ofNat 64 dst), 8⟩
    rw [← BitVec.ofNat_add]
    exact c.stackData true (80 + dst) 8 dstFits

private theorem transfer_local_frame (s : Cpu) (live : s.ms = none) (src dst : Val) :
    let t := execute (transferWord src dst .rsp 5) s
    t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  rw [transferWord_effect s src dst .rsp 5 (by decide) live]
  exact ⟨Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), live⟩

theorem squareCopy_observed {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 158#64) (live : s.ms = none) (text : loaded instructions base s)
    (stack : s.regs.get .rsp = localStack c.cpu) :
    LinkedReplay base c.auth s (publicEvents powerSquareCopy s) (squareCopy s) := by
  let p := transferWord 64#64 32#64 .rsp 5
  let q := transferWord 72#64 40#64 .rsp 5
  let r := transferWord 80#64 48#64 .rsp 5
  let t := transferWord 88#64 56#64 .rsp 5
  let a := execute p s
  let b := execute q a
  let d := execute r b
  have x := transfer_local_frame s live 64#64 32#64
  have y := transfer_local_frame a x.2 72#64 40#64
  have z := transfer_local_frame b y.2 80#64 48#64
  refine fragment_observed (off := 158) (ops := powerSquareCopy) (by decide +kernel) pc text c.wrapperCode ?_
    (squareCopy_effect s live).2.2.2
  change DataGrants c.auth (p ++ q ++ r ++ t) s
  rw [List.append_assoc, List.append_assoc, data_grants_append, data_grants_append, data_grants_append]
  exact ⟨transfer_local_grants c s live stack 64 32 (by decide) (by decide),
    transfer_local_grants c a x.2 (x.1.trans stack) 72 40 (by decide) (by decide),
    transfer_local_grants c b y.2 (y.1.trans (x.1.trans stack)) 80 48 (by decide) (by decide),
    transfer_local_grants c d z.2 (z.1.trans (y.1.trans (x.1.trans stack))) 88 56 (by decide) (by decide)⟩

theorem squareCopy_path {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 158#64) (live : s.ms = none) (text : loaded instructions base s)
    (stack : s.regs.get .rsp = localStack c.cpu) :
    Path base c.auth s (squareCopy s) :=
  ⟨_, squareCopy_observed c s pc live text stack⟩

private def probeEvents (pc word : Val) : List Event :=
  [(pc, move .rax .r12, []), (pc + 3#64, powerLimbSelect, []),
    (pc + 7#64, powerLimbLoad, [⟨false, word, 8⟩]),
    (pc + 12#64, countMove, []), (pc + 15#64, shiftByCL, []),
    (pc + 18#64, testLowBit, []), (pc + 20#64, powerSkip, [])]

theorem probe_events (s : Cpu) (i : Fin 255) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    publicEvents probeCode s = probeEvents s.rip (powerLimbAddress s i.val) := by
  let a := step (move .rax .r12) s
  let b := step powerLimbSelect a
  let d := step powerLimbLoad b
  let loaded := step countMove d
  let shifted := step shiftByCL loaded
  let tested := step testLowBit shifted
  have move := move_effect s .rax .r12 live
  have alive : a.ms = none := (congrArg Cpu.ms move).trans live
  obtain ⟨_, atB, _, _, bLive⟩ := select_limb_effect a alive
  have load := powerLimbLoad_effect b bLive
  have bpc : b.rip = s.rip + 7#64 := by
    change (step powerLimbSelect a).rip = _
    rw [show (step powerLimbSelect a).rip = _ from atB, show a.rip = _ from congrArg Cpu.rip move, BitVec.add_assoc]
    rfl
  have dpc : d.rip = s.rip + 12#64 := by
    rw [show d.rip = _ from congrArg Cpu.rip load, bpc, BitVec.add_assoc]
    rfl
  have lpc : loaded.rip = s.rip + 15#64 := (powerProbeLoad_effect s i live index).1
  have lLive : loaded.ms = none := (powerProbeLoad_effect s i live index).2.2.2.1
  obtain ⟨_, atShift, sLive, _⟩ := shift_data loaded lLive
  obtain ⟨_, atTest, _, _⟩ := test_data shifted sLive
  have shiftPC : shifted.rip = s.rip + 18#64 := by
    rw [show shifted.rip = _ from atShift, lpc, BitVec.add_assoc]
    rfl
  have testPC : tested.rip = s.rip + 20#64 := by
    rw [show tested.rip = _ from atTest, shiftPC, BitVec.add_assoc]
    rfl
  have operand : powerLimbEA.addr b (b.rip + 5#64) = powerLimbAddress s i.val := by
    simpa [powerLimbEA, Ea.addr, Ea.offset, Scale.toVal] using probeLimbPosition s i live index
  change ([(s.rip, _, []), (a.rip, _, []), (b.rip, _, [⟨false, powerLimbEA.addr b (b.rip + 5#64), 8⟩]),
    (d.rip, _, []), (loaded.rip, _, []), (shifted.rip, _, []), (tested.rip, _, [])] : List Event) = _
  rw [show a.rip = _ from congrArg Cpu.rip move, operand, bpc, dpc, lpc, shiftPC, testPC]
  rfl

theorem probe_events_eq {s t : Cpu} (i : Fin 255) (sl : s.ms = none) (tl : t.ms = none)
    (si : s.regs.get .r12 = BitVec.ofNat 64 i.val) (ti : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pc : s.rip = t.rip) (addr : s.regs.get .r13 = t.regs.get .r13) :
    publicEvents probeCode s = publicEvents probeCode t := by
  rw [probe_events s i sl si, probe_events t i tl ti, pc, powerLimbAddress, powerLimbAddress, addr]

theorem latch_events_eq {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none) (pc : s.rip = t.rip) :
    publicEvents powerLatchCode s = publicEvents powerLatchCode t := by
  let branch : Instr := ⟨.jcc .ge (-108#64), 2⟩
  change [(s.rip, decrement, []), ((step decrement s).rip, branch, [])] =
    [(t.rip, decrement, []), ((step decrement t).rip, branch, [])]
  rw [Crypto.X25519.Invert.X86_64.decrement_effect s sl, Crypto.X25519.Invert.X86_64.decrement_effect t tl, pc]

end Crypto.Ed25519.FePow.X86_64
