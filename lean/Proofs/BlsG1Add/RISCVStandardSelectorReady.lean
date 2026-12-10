import Proofs.BlsG1Add.RISCVStandardPrepare
import Proofs.BlsG1Add.ARMInfinityValue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open EthLib.Cryptography.Bls (G1 Fp)

theorem work_extent {base : Addr} (c : Invocation base) (off : Nat) (fits : off+144 ≤ 720) :
    (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)).Valid :=
  slice_valid _ off 144 (layout_valid c).work (by exact fits) (by decide)

theorem work_contains {base : Addr} (c : Invocation base) (off : Nat) (fits : off+144 ≤ 720)
    (p : Addr) (hit : (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)).Contains p) :
    (stackRegion c.cpu).Contains p :=
  work_inside c p (slice_inside _ off 144 (layout_valid c).work (by exact fits) (by decide) p hit)

theorem probe_rights {base : Addr} (c : Invocation base) {s : CPU} (front : Front c s) (p : Probe) :
    ProbeRights p s := by
  have stack (off : Nat) (aligned : off % 8 = 0) (fits : off+48 ≤ 720) (i : Fin 6) :
      (Access.read ((layout c.cpu).work+BitVec.ofNat 64 off+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true := by
    apply front.permissions
    have work := congrArg Crypto.Baseline.Region.base (work_slice c.cpu)
    rw [show (layout c.cpu).work = (stackRegion c.cpu).base+BitVec.ofNat 64 672 from work,
      BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact c.readStack _ (by omega) (by change _ ≤ 1504; have := i.isLt; omega)
  have source (side : Bool) (i : Fin 6) :
      (Access.read (source (layout c.cpu) side+96#64+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true := by
    apply front.permissions
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
    exact c.readSource side _ (by omega) (by change _ ≤ 144; have := i.isLt; omega)
  refine ⟨?_,?_⟩
  · intro i
    cases p
    · simp only [Probe.left,Probe.operands,front.ready.work]; exact stack 192 (by decide) (by decide) i
    · simp only [Probe.left,Probe.operands,front.ready.work]; exact stack 96 (by decide) (by decide) i
    · simp only [Probe.left,Probe.operands,front.ready.second]; exact source true i
    · simp only [Probe.left,Probe.operands,front.ready.first]; exact source false i
  · intro compare i
    cases p
    · simp only [Probe.right,Probe.operands,front.ready.work]; exact stack 240 (by decide) (by decide) i
    · simp only [Probe.right,Probe.operands,front.ready.work]; exact stack 144 (by decide) (by decide) i
    · cases compare
    · cases compare

def fillStart (s : CPU) := execute setupFill (scanned s)
def filled (s : CPU) := fillLoop (fillStart s) 6
def readyLoop (s : CPU) := execute setupLoop (filled s)

def prepTrace (s : CPU) :=
  scanTraceAll s ++ observations (aesOps setupFill) (scanned s) ++ fillTrace (fillStart s) 6 ++
    observations (aesOps setupLoop) (filled s)

structure Ready {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  rights : SelectionRights t
  counter : t.reg 7#5 = 18#64
  mask : Masks t (Probe.firstZero.answer s) (Probe.secondZero.answer s) (Probe.sameU.answer s) (Probe.sameS.answer s)
  first : t.reg 10#5 = (layout c.cpu).first
  second : t.reg 11#5 = (layout c.cpu).second
  output : t.reg 12#5 = (layout c.cpu).work+576#64
  work : t.reg 29#5 = (layout c.cpu).work
  stack : t.reg 2#5 = (layout c.cpu).work
  link : t.reg 1#5 = c.cpu.pc+390#64
  pc : t.pc = Image.selector.addr c.cpu+208#64
  frame : ∀ p, ¬(pointRegion (layout c.cpu).work).Contains p → t.mem.cells p = s.mem.cells p
  infinity : pointValue t.mem (layout c.cpu).work = coordinates (G1.zero : G1 Fp)

private theorem candidate_rights {base : Addr} (c : Invocation base) {s : CPU}
    (first : s.reg 10#5 = (layout c.cpu).first) (second : s.reg 11#5 = (layout c.cpu).second)
    (out : s.reg 12#5 = (layout c.cpu).work+576#64) (work : s.reg 29#5 = (layout c.cpu).work)
    (carry : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) : SelectionRights s := by
  have workRead (off : Nat) (aligned : off % 8 = 0) (fits : off+144 ≤ 720) (i : Fin 18) :
      (Access.read ((layout c.cpu).work+BitVec.ofNat 64 off+BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted s.mem = true := by
    apply carry
    have pos := congrArg Crypto.Baseline.Region.base (work_slice c.cpu)
    rw [show (layout c.cpu).work = (stackRegion c.cpu).base+BitVec.ofNat 64 672 from pos,
      BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact c.readStack _ (by omega) (by change _ ≤ 1504; have := i.isLt; omega)
  have apart (off : Nat) (fits : off+144 ≤ 576) :
      (pointRegion ((layout c.cpu).work+576#64)).Disjoint
        (pointRegion ((layout c.cpu).work+BitVec.ofNat 64 off)) := by
    intro p hit
    exact BlsFp12Conjugate.slices_disjoint (workRegion (layout c.cpu)) off 144 576 144 (layout_valid c).work
      fits (by change _ ≤ 720; decide) (by decide) (by decide) p ⟨hit.2,hit.1⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    cases k <;> simp only [Candidate.address,first,second,work]
    · exact c.sourceValid false
    · exact c.sourceValid true
    · exact work_extent c 576 (by decide)
    · exact work_extent c 288 (by decide)
    · simpa using work_extent c 0 (by decide)
  · rw [out]; exact work_extent c 576 (by decide)
  · intro k
    cases k <;> simp only [Candidate.address,first,second,work,out]
    · exact .inr (fun p h => c.stackSource false p ⟨work_contains c 576 (by decide) p h.1,h.2⟩)
    · exact .inr (fun p h => c.stackSource true p ⟨work_contains c 576 (by decide) p h.1,h.2⟩)
    · exact .inl trivial
    · exact .inr (apart 288 (by decide))
    · exact .inr (by simpa using apart 0 (by decide))
  · intro k i
    cases k <;> simp only [Candidate.address,first,second,work]
    · exact carry _ (c.readSource false _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
    · exact carry _ (c.readSource true _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
    · exact workRead 576 (by decide) (by decide) i
    · exact workRead 288 (by decide) (by decide) i
    · simpa using workRead 0 (by decide) (by decide) i
  · intro i
    rw [out]
    have pos := congrArg Crypto.Baseline.Region.base (work_slice c.cpu)
    rw [show (layout c.cpu).work = (stackRegion c.cpu).base+BitVec.ofNat 64 672 from pos,
      BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
    exact carry _ (c.writeStack _ (by omega) (by change _ ≤ 1504; have := i.isLt; omega))

attribute [local irreducible] execute probeResult fillLoop

theorem prepare_selector {base : Addr} (c : Invocation base) {s : CPU} (front : Front c s) :
    Path c.cpu s (prepTrace s) (readyLoop s) ∧ Ready c s (readyLoop s) := by
  obtain ⟨probe,keep,pc,mask⟩ := run_probes front.ready.placed front.ready.pc (probe_rights c front)
  let start := fillStart s
  let build := filled s
  let done := readyLoop s
  have fillStartEffect : SetupFill (scanned s) start := setup_fill _
  have pool : start.reg 29#5 = (oneRegion c.cpu).base := fill_pool_address pc
  have work : start.reg 30#5 = (layout c.cpu).work := fillStartEffect.dst.trans (keep.work.trans front.ready.work)
  have fillInit := fill_setup_path (probe.keeps_placed front.ready.placed) pc
  have before := probe.append fillInit
  have grants (a : Access) (prior : a.permitted c.cpu.mem = true) : a.permitted start.mem = true :=
    before.keeps_grant a (front.permissions a prior)
  have target : (pointRegion (layout c.cpu).work).Valid := by simpa using work_extent c 0 (by decide)
  have fillRights : FillRights start := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [pool]; exact c.oneValid
    · rw [work]; exact target
    · rw [work,pool]
      exact fun p h => c.stackOne p ⟨work_contains c 0 (by decide) p (by simpa using h.1),h.2⟩
    · intro i
      rw [pool]
      exact grants _ (c.readOne _ (by omega) (by change _ ≤ 48; have := i.isLt; omega))
    · intro i
      rw [work]
      have pos := congrArg Crypto.Baseline.Region.base (work_slice c.cpu)
      rw [show (layout c.cpu).work = (stackRegion c.cpu).base+BitVec.ofNat 64 672 from pos,
        BitVec.add_assoc,← BitVec.ofNat_add]
      exact grants _ (c.writeStack _ (by omega) (by change _ ≤ 1504; have := i.isLt; omega))
  have atFill : start.pc = Image.selector.addr c.cpu+178#64 := by
    rw [fillStartEffect.pc,pc,BitVec.add_assoc]; rfl
  have path := fill_path (before.keeps_placed front.ready.placed) atFill fillRights fillStartEffect.count 6 (by decide)
  have through := before.append path
  have filling : FillFacts start build 6 := fill_facts start fillRights fillStartEffect.count 6 (by decide)
  have atEnd : build.pc = Image.selector.addr c.cpu+204#64 := by
    rw [filling.pc,if_pos rfl,atFill,BitVec.add_assoc]; rfl
  have later := loop_setup_path (through.keeps_placed front.ready.placed) atEnd
  have final := through.append later
  have last : SetupLoop build done := setup_loop _
  have retained (r : Reg) (a : r ≠ 7#5) (b : r ≠ 28#5) (d : r ≠ 29#5) (e : r ≠ 30#5) :
      done.reg r = (scanned s).reg r :=
    (last.stable r a d).trans ((filling.stable r a b d e).trans (fillStartEffect.stable r a d e))
  have first := (retained 10#5 (by decide) (by decide) (by decide) (by decide)).trans
    (keep.first.trans front.ready.first)
  have second := (retained 11#5 (by decide) (by decide) (by decide) (by decide)).trans
    (keep.second.trans front.ready.second)
  have output := (retained 12#5 (by decide) (by decide) (by decide) (by decide)).trans
    (keep.result.trans front.ready.result)
  have cursor : done.reg 29#5 = (layout c.cpu).work :=
    last.ptr.trans ((filling.stable 13#5 (by decide) (by decide) (by decide) (by decide)).trans
      ((fillStartEffect.stable 13#5 (by decide) (by decide) (by decide)).trans (keep.work.trans front.ready.work)))
  have keepMemory : ∀ p, ¬(pointRegion (layout c.cpu).work).Contains p → done.mem.cells p = s.mem.cells p := by
    intro p outside
    rw [last.memory]
    exact (fill_outside start fillRights fillStartEffect.count p (work.symm ▸ outside)).trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) (fillStartEffect.memory.trans keep.mem))
  have one : (readWords start.mem (start.reg 29#5)).value = 2^384%modulus := by
    rw [pool,fillStartEffect.memory,keep.mem]
    exact front.one
  have zero : pointValue done.mem (layout c.cpu).work = coordinates (G1.zero : G1 Fp) := by
    rw [last.memory,← work,show build = fillLoop start 6 from rfl,
      infinity_value start fillRights fillStartEffect.count,one,Crypto.BlsG1Add.ARM64.infinity_coordinates]
  have place : done.pc = Image.selector.addr c.cpu+208#64 := by rw [last.pc,atEnd,BitVec.add_assoc]; rfl
  refine ⟨final,⟨candidate_rights c first second output cursor (fun a h => final.keeps_grant a (front.permissions a h)),
    last.count,⟨?_,?_,?_,?_⟩,first,second,output,cursor,?_,?_,place,keepMemory,zero⟩⟩
  · exact (retained 17#5 (by decide) (by decide) (by decide) (by decide)).trans mask.1
  · exact (retained 16#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.1
  · exact (retained 15#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.2.1
  · exact (retained 14#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.2.2
  · exact (retained 2#5 (by decide) (by decide) (by decide) (by decide)).trans (keep.stack.trans front.ready.stack)
  · exact (retained 1#5 (by decide) (by decide) (by decide) (by decide)).trans (keep.link.trans front.ready.link)

end Crypto.BlsG1Add.Standard.RISCV64
