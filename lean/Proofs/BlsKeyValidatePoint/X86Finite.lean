import Proofs.BlsG1Double.Representation
import Proofs.BlsG1Add.Predicates
import Proofs.BlsKeyValidatePoint.X86Prefix
import Proofs.BlsG1InSubgroup.X86ProbeReplay
import Proofs.BlsKeyValidatePoint.Reference

set_option maxRecDepth 25000
set_option maxHeartbeats 1000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded DataGrants)
open Crypto.BlsG1Neg.X86_64 (observations replay_observes CodeAuthority)
open Crypto.BlsG1InSubgroup.X86_64 (Probe)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFp12Conjugate (slice_inside)

def scan : List Instr := Probe.productZ.code
def finiteBranch : Instr := ⟨.jcc .e 315#64, 6⟩

theorem finite_bytes (adx : Bool) :
    checkFragmentIn (bytes adx) 41 scan = true ∧
      checkFragmentIn (bytes adx) 90 [statusTest, finiteBranch] = true := by
  cases adx <;> decide +kernel

private theorem branch_data (rights : Authority) (s : Cpu) : DataGrants rights [statusTest, finiteBranch] s := by
  simp [statusTest, finiteBranch, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

private theorem gate_exec (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 324#64) = true) :
    let t := execute [statusTest, finiteBranch] s
    t.rip = s.rip + (if s.regs.get .rax = 0 then 324#64 else 9#64) ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + 321#64) = true := by
    rw [pos, BitVec.add_assoc]; exact target
  change (step finiteBranch mid).rip = _ ∧ (step finiteBranch mid).regs = s.regs ∧
    (step finiteBranch mid).mem = s.mem ∧ (step finiteBranch mid).ms = none
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step finiteBranch mid = {mid with rip := mid.rip + (6#64 + 315#64)} := by
      simp [finiteBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip,
        Op.lockIllegal, branchTarget, BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]; simp [zero, BitVec.add_assoc]
  · have transition : step finiteBranch mid = {mid with rip := mid.rip + 6#64} := by
      simp [finiteBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [zero, pos, BitVec.add_assoc]

private theorem gate_trace (s : Cpu) (live : s.ms = none) :
    observations [statusTest, finiteBranch] s = [(s.rip,statusTest,[]),(s.rip+3#64,finiteBranch,[])] := by
  simp [statusTest, finiteBranch, observations,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,
    Cpu.undefBit,Cpu.setFlags,Cpu.setRip]

private theorem scan_access (i : Instr) (hi : i ∈ scan) (q : Cpu) :
    BlsFpNeg.X86_64.localAccesses q i = P256.ModAdd.X86_64.dataAccesses q i := by
  simp only [scan, Probe.code, Probe.head, Probe.source, Probe.offset, Probe.width,
    Crypto.BlsG1Double.Standard.X86_64.testWord] at hi
  simp at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl

private theorem scan_effects (ops : List Instr) (s : Cpu) (rights : Authority)
    (inside : ∀ i ∈ ops, i ∈ scan)
    (grants : P256.ModAdd.X86_64.DataGrants rights ops s) :
    DataGrants rights ops s ∧ observations ops s = wrapperEvents ops s := by
  induction ops generalizing s with
  | nil => exact ⟨True.intro, rfl⟩
  | cons i tail ih =>
    obtain ⟨⟨data, reads, safe⟩, rest⟩ := grants
    obtain ⟨next, events⟩ := ih (step i s)
      (fun op h => inside op (List.mem_cons_of_mem _ h)) rest
    have access := scan_access i (inside i List.mem_cons_self) s
    exact ⟨⟨⟨data, access.trans reads, safe⟩, next⟩,
      by simp only [observations, wrapperEvents, access, events]⟩

structure FiniteResult (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu)
    (point : BlsG1Neg.Point) (events : List Event) : Prop where
  run : LinkedReplay (family adx base) rights s events t
  pc : t.rip = base + (if finite point then 99#64 else 414#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  memory : t.mem = s.mem
  live : t.ms = none

theorem finite_path {adx base rights s point}
    (pc : s.rip = base + 41#64)
    (image : loaded (bytes adx) base s) (code : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (target : canonical (base + 414#64) = true)
    (read : ∀ j < 48, canonical (s.regs.get .rsp + 96#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (s.regs.get .rsp + 96#64 + BitVec.ofNat 64 j))
    (stored : readPoint (byteView s.mem) (s.regs.get .rsp) = point) :
    ∃ t, FiniteResult adx base rights s t point
      (wrapperEvents scan s ++ [(base + 90#64,statusTest,[]),(base + 93#64,finiteBranch,[])]) := by
  let mid := execute scan s
  have probe : Crypto.BlsG1InSubgroup.X86_64.ProbeEffect Probe.productZ s mid :=
    Probe.productZ.effect s live
  obtain ⟨data, scanTrace⟩ := scan_effects scan s rights (fun _ h => h)
    (Probe.productZ.data s rights live read)
  obtain ⟨_, first⟩ := wrapper_replay (finite_bytes adx).1 pc image code data probe.live
  have next : mid.rip = base + 90#64 := by
    rw [probe.pc, pc, show BitVec.ofNat 64 Probe.productZ.width = 5#64 from rfl]
    bv_omega
  have checked := gate_exec mid probe.live (by rw [next, BitVec.add_assoc]; exact target)
  obtain ⟨pos, regs, mem, active⟩ := checked
  have kept : loaded (bytes adx) base mid := by
    intro j fit
    change UInt8.ofBitVec (mid.mem.read _) = _
    rw [probe.memory]
    exact image j fit
  obtain ⟨_, second⟩ := wrapper_replay (finite_bytes adx).2 next kept code
    (branch_data rights mid) active
  have firstTrace := wrapper_link ((replay_observes first).trans scanTrace ▸ first)
  have secondTrace := wrapper_link ((replay_observes second).trans (gate_trace mid probe.live) ▸ second)
  rw [next, BitVec.add_assoc] at secondTrace
  have value : (BlsFpNeg.ARM64.readWords (byteView s.mem) (s.regs.get .rsp + 96#64)).value =
      EthLib.Base.ByteOrder.ofLE point.z := by
    rw [← stored, BlsG1Double.readPoint, BlsFpNeg.ofLE_words]
  have zero : (mid.regs.get .rax == 0) = !finite point := by
    rw [probe.reduced]
    change ((BlsFpMul.X86_64.readLimbs s.mem (s.regs.get .rsp + 96#64)).orReduce == 0) = _
    have words : BlsFpMul.X86_64.readLimbs s.mem (s.regs.get .rsp + 96#64) =
        BlsFpNeg.ARM64.readWords (byteView s.mem) (s.regs.get .rsp + 96#64) := by
      simp only [BlsFpMul.X86_64.readLimbs, BlsFpNeg.ARM64.readWords, Crypto.X86_64.byteView_read64]
      rfl
    rw [words, Crypto.BlsG1Add.zero_reduce, value]
    apply Bool.eq_iff_iff.mpr
    simp [finite, beq_iff_eq]
  refine ⟨_, ⟨firstTrace.append secondTrace, ?_, ?_, ?_, mem.trans probe.memory, active⟩⟩
  · rw [pos, next]
    have isZero : mid.regs.get .rax = 0 ↔ finite point = false := by
      rw [← beq_iff_eq, zero]
      simp
    by_cases z : mid.regs.get .rax = 0
    · simp only [if_pos z, isZero.mp z, Bool.false_eq_true, if_false]
      bv_omega
    · cases ok : finite point
      · exact (z (isZero.mpr ok)).elim
      · simp only [if_neg z, if_true]
        bv_omega
  · rw [regs]; exact probe.saved .rsp (by decide) (by decide)
  · rw [regs]; exact probe.saved .rbp (by decide) (by decide)

structure Checked (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu)
    (point : BlsG1Neg.Point) (events : List Event) : Prop where
  run : LinkedReplay (family adx base) rights s events t
  pc : t.rip = base + (if finite point then 99#64 else 414#64)
  stack : t.regs.get .rsp = s.regs.get .rsp - 216#64
  dst : t.regs.get .rbp = s.regs.get .rsi
  live : t.ms = none
  slots : KeptSlots s t
  output : ∀ p, (BlsG1Uncompress.X86_64.callerOutput s).Contains p → t.mem.read p = s.mem.read p
  point : readPoint (byteView t.mem) (pointSlot s).base = point

private theorem check_point {adx base rights s x es point}
    (res : Resources adx base rights s) (pa : Parsed adx base rights s x es)
    (ref : BlsG1Uncompress.reference (callerEncoded s) = some point) :
    ∃ y, Checked adx base rights s y point
      (es ++ (wrapperEvents scan x ++ [(base + 90#64,statusTest,[]),(base + 93#64,finiteBranch,[])])) := by
  have pc : x.rip = base + 41#64 := by simpa [ref] using pa.pc
  have granted (j : Nat) (fit : j < 48) :
      canonical (x.regs.get .rsp + 96#64 + BitVec.ofNat 64 j) = true ∧
      rights.readable (x.regs.get .rsp + 96#64 + BitVec.ofNat 64 j) := by
    rw [pa.stack]
    apply res.wrapper.read
    have valid : (pointSlot s).Valid := by
      rw [point_slice]
      exact BlsFp12Conjugate.slice_valid _ _ _ res.wrapper.extent (by change _ ≤ 2512; decide) (by decide)
    have hit := caller_region_contains_offset (pointSlot s) valid (96 + j) (by
      change 96 + j < 144
      omega)
    change (pointSlot s).Contains (s.regs.get .rsp - 216#64 + BitVec.ofNat 64 (96 + j)) at hit
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, point_slice s] at hit
    exact slice_inside (fullStack s) 2288 144 res.wrapper.extent
      (by change 2288 + 144 ≤ 2512; decide) (by decide)
      (s.regs.get .rsp - 216#64 + 96#64 + BitVec.ofNat 64 j) hit
  have stored : readPoint (byteView x.mem) (x.regs.get .rsp) = point := by
    rw [pa.stack]
    exact pa.point point ref
  have image : loaded (bytes adx) base x :=
    pa.run.keeps_code ⟨res.wrapper.code.code, res.wrapper.code.separate⟩ res.wrapper.loaded
  obtain ⟨y, q⟩ := finite_path (adx := adx) (base := base) (rights := rights) (s := x) pc
    image res.wrapper.code pa.live res.wrapper.reject granted stored
  refine ⟨y, pa.run.append q.run, q.pc, q.stack.trans pa.stack, q.output.trans pa.dst, q.live,
    pa.slots.relay (fun p _ => congrArg (fun m : Mem => m.read p) q.memory), ?_, ?_⟩
  · rw [q.memory]
    exact pa.output
  · rw [q.memory]
    exact pa.point point ref

theorem pair_check {adx base ra rb a b es x y point}
    (left : Resources adx base ra a) (right : Resources adx base rb b) (same : SamePublic a b)
    (pa : Parsed adx base ra a x es) (pb : Parsed adx base rb b y es)
    (ref : BlsG1Uncompress.reference (callerEncoded a) = some point) :
    ∃ more u v, Checked adx base ra a u point more ∧ Checked adx base rb b v point more ∧
      more.length = es.length + 16 := by
  have refB := same.bytes ▸ ref
  obtain ⟨u, aRun⟩ := check_point left pa ref
  obtain ⟨v, bRun⟩ := check_point right pb refB
  have pc : x.rip = y.rip := by
    rw [pa.pc, pb.pc, ref, refB]
  have sp : x.regs.get Probe.productZ.source = y.regs.get Probe.productZ.source := by
    change x.regs.get .rsp = y.regs.get .rsp
    rw [pa.stack, pb.stack, same.stack]
  unfold scan at aRun bRun
  rw [← Probe.productZ.public_events pc sp pa.live pb.live] at bRun
  refine ⟨_, u, v, aRun, bRun, ?_⟩
  have n : ∀ (code : List Instr) (s : Cpu), (wrapperEvents code s).length = code.length := by
    intro code
    induction code with
    | nil => intro s; rfl
    | cons i rest ih => intro s; simp [wrapperEvents, ih]
  rw [List.length_append, List.length_append, n]
  rfl

end Crypto.BlsKeyValidatePoint.X86_64
