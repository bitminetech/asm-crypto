import Proofs.KzgShiftVals.RISCVLoop
import Proofs.KzgFrMul.RISCVTrace

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute observations PublicFlow publicPath public_path)
open Crypto.Kzg.FrMul.RISCV64 (initialRegisters public_trace)
open Crypto.BlsG1Neg.RISCV64 (copyIterations)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Bls (Fr)

structure SamePublic {base : Addr} (c d : Invocation base) : Prop where
  n : c.n = d.n
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  values : c.cpu.reg 10#5 = d.cpu.reg 10#5
  countPointer : c.cpu.reg 11#5 = d.cpu.reg 11#5
  factor : c.cpu.reg 12#5 = d.cpu.reg 12#5
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5

def loopRegisters : List Reg := [2#5, 9#5, 18#5, 19#5, 20#5]

theorem loop_public {base : Addr} {c d : Invocation base} {s t : CPU} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) :
    PublicFlow loopRegisters s t := by
  refine ⟨left.pc.trans right.pc.symm, ?_⟩
  intro r member
  simp only [loopRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact left.stack.trans ((congrArg (· - 176#64) same.stack).trans right.stack.symm)
  · exact left.values.trans (same.values.trans right.values.symm)
  · exact left.count.trans ((congrArg (BitVec.ofNat 64) same.n).trans right.count.symm)
  · exact left.factor.trans (same.factor.trans right.factor.symm)
  · exact left.index.trans right.index.symm

private theorem test_public {s t : CPU} (p : PublicFlow loopRegisters s t) :
    observations testIndex s = observations testIndex t ∧ PublicFlow loopRegisters (tested s) (tested t) :=
  public_path (by decide +kernel) p

private theorem site_setup_public (site : Site) {s t : CPU} (p : PublicFlow loopRegisters s t) :
    observations site.code s = observations site.code t := by
  cases site
  · obtain ⟨out, checked⟩ := Option.isSome_iff_exists.mp
      (show (publicPath Site.value.code loopRegisters).isSome = true by decide +kernel)
    exact (public_path checked p).1
  · obtain ⟨out, checked⟩ := Option.isSome_iff_exists.mp
      (show (publicPath Site.power.code loopRegisters).isSome = true by decide +kernel)
    exact (public_path checked p).1

private theorem site_args_public (site : Site) {base : Addr} {s t : CPU} (p : PublicFlow loopRegisters s t)
    (leftPC : s.pc = base + BitVec.ofNat 64 site.start) (rightPC : t.pc = base + BitVec.ofNat 64 site.start) :
    PublicFlow initialRegisters (site.called s) (site.called t) := by
  have ⟨destS, leftS, rightS, _, keepS⟩ := site.arguments leftPC
  have ⟨destT, leftT, rightT, _, keepT⟩ := site.arguments rightPC
  have dest : site.destination s = site.destination t := by
    cases site
    · simp only [Site.destination, p.regs 20#5 (by decide), p.regs 9#5 (by decide)]
    · exact p.regs 2#5 (by decide)
  have last : site.operand s = site.operand t := by
    cases site
    · exact p.regs 2#5 (by decide)
    · exact p.regs 19#5 (by decide)
  refine ⟨(site.destination_pc leftPC).trans (site.destination_pc rightPC).symm, ?_⟩
  intro r member
  simp only [initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (site.link_register leftPC).trans (site.link_register rightPC).symm
  · exact (keepS 2#5 (by decide)).trans ((p.regs 2#5 (by decide)).trans (keepT 2#5 (by decide)).symm)
  · exact leftS.trans (dest.trans leftT.symm)
  · exact rightS.trans (last.trans rightT.symm)
  · exact destS.trans ((congrArg (· + 32#64) (p.regs 2#5 (by decide))).trans destT.symm)

private theorem copy_public (site : Site) {s t : CPU} (flow : PublicFlow loopRegisters s t) :
    site.copyEvents s = site.copyEvents t := by
  have start : PublicFlow (0#5 :: loopRegisters) s t := by
    refine ⟨flow.pc, fun r h => ?_⟩
    rcases List.mem_cons.mp h with zero | reg
    · subst r
      exact (Crypto.RISCV64.reg_zero s).trans (Crypto.RISCV64.reg_zero t).symm
    · exact flow.regs r reg
  obtain ⟨regs, checked⟩ := Option.isSome_iff_exists.mp
    (show (publicPath site.copySetup (0#5 :: loopRegisters)).isSome = true by cases site <;> decide +kernel)
  have setup := public_path checked start
  have left := site.copy_fields s
  have right := site.copy_fields t
  have dst : site.copyDestination s = site.copyDestination t := by
    cases site
    · simp only [Site.copyDestination, flow.regs 20#5 (by decide), flow.regs 9#5 (by decide)]
    · exact flow.regs 2#5 (by decide)
  have copy : PublicFlow [0#5, 7#5, 29#5, 30#5] (site.cursors s) (site.cursors t) := by
    refine ⟨setup.2.pc, fun r member => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact left.count.trans right.count.symm
    · exact left.source.trans ((congrArg (· + 32#64) (flow.regs 2#5 (by decide))).trans right.source.symm)
    · exact left.destination.trans (dst.trans right.destination.symm)
  obtain ⟨done, certificate⟩ := Option.isSome_iff_exists.mp
    (show (publicPath (copyIterations 4) [0#5, 7#5, 29#5, 30#5]).isSome = true by decide +kernel)
  rw [Site.copyEvents, Site.copyEvents, setup.1, (public_path certificate copy).1]

theorem Site.same_trace (site : Site) {base : Addr} {s t : CPU}
    {scratchS temporaryS scratchT temporaryT : Crypto.Baseline.Region}
    {a b c d : Fr} (flow : PublicFlow loopRegisters s t)
    (left : s.pc = base + BitVec.ofNat 64 site.start) (right : t.pc = base + BitVec.ofNat 64 site.start)
    (workedS : site.Effect base scratchS temporaryS s (site.result s) a b)
    (workedT : site.Effect base scratchT temporaryT t (site.result t) c d) :
    site.events s = site.events t := by
  have after : PublicFlow loopRegisters (site.child s) (site.child t) :=
    ⟨workedS.childPC.trans workedT.childPC.symm,
      fun r h => (workedS.childRegisters r h).trans ((flow.regs r h).trans (workedT.childRegisters r h).symm)⟩
  rw [Site.events, Site.events, site_setup_public site flow, public_trace (site_args_public site flow left right),
    copy_public site after]

private theorem flow_after_call (site : Site) {base : Addr} {scratch₁ temporary₁ scratch₂ temporary₂ : Crypto.Baseline.Region}
    {s t u v : CPU} {a b c d : Fr}
    (shared : PublicFlow loopRegisters s t)
    (left : site.Effect base scratch₁ temporary₁ s u a b) (right : site.Effect base scratch₂ temporary₂ t v c d) :
    PublicFlow loopRegisters u v :=
  ⟨left.pc.trans right.pc.symm,
    fun r h => (left.registers r h).trans ((shared.regs r h).trans (right.registers r h).symm)⟩

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

def iterationLength : Nat := 68 + 2 * Crypto.Kzg.FrMul.RISCV64.program.length

theorem iteration_length (s : CPU) : (iterationTrace s).length = iterationLength := by
  simp only [iterationTrace, valueTrace, Site.events, Site.copyEvents, List.length_append, observations_length, iterationLength]
  have a : testIndex.length = 1 := rfl
  have b : Site.value.code.length = 5 := rfl
  have c : Site.power.code.length = 4 := rfl
  have d : nextIndex.length = 2 := rfl
  have e : Site.value.copySetup.length = 5 := rfl
  have f : Site.power.copySetup.length = 3 := rfl
  have g : (copyIterations 4).length = 24 := rfl
  omega

theorem iteration_public {base : Addr} {c d : Invocation base} {s t : CPU} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) (fits : i < c.n) :
    iterationTrace s = iterationTrace t := by
  have fits' : i < d.n := same.n ▸ fits
  have test := test_public (loop_public same left right)
  have pcL : (tested s).pc = base + BitVec.ofNat 64 Site.value.start :=
    (test_pc left.pc left.index left.count left.range (count_fits c.valuesValid)).trans
      (by rw [if_neg (by omega : i ≠ c.n)]; rfl)
  have pcR : (tested t).pc = base + BitVec.ofNat 64 Site.value.start :=
    (test_pc right.pc right.index right.count right.range (count_fits d.valuesValid)).trans
      (by rw [if_neg (by omega : i ≠ d.n)]; rfl)
  obtain ⟨valueS, effectS, pointS⟩ := update_value left fits
  obtain ⟨valueT, effectT, pointT⟩ := update_value right fits'
  have callOne := Site.value.same_trace test.2 pcL pcR effectS effectT
  have forPower := flow_after_call Site.value test.2 effectS effectT
  obtain ⟨_, powerS, _⟩ := update_power left fits valueS effectS pointS
  obtain ⟨_, powerT, _⟩ := update_power right fits' valueT effectT pointT
  have callTwo := Site.power.same_trace forPower effectS.pc effectT.pc powerS powerT
  have forLatch := flow_after_call Site.power forPower powerS powerT
  obtain ⟨out, check⟩ := Option.isSome_iff_exists.mp
    (show (publicPath nextIndex loopRegisters).isSome = true by decide +kernel)
  have latch := (public_path check forLatch).1
  simp only [iterationTrace, valueTrace, test.1, callOne, callTwo, latch]

theorem loop_paired {base : Addr} {c d : Invocation base} {s t : CPU} {i : Nat}
    (same : SamePublic c d) (left : LoopAt c s i) (right : LoopAt d t i) :
    ∃ u v trace, trace.length = iterationLength * (c.n - i) ∧
      Path base s trace u ∧ Path base t trace v ∧ LoopAt c u c.n ∧ LoopAt d v d.n := by
  have range := left.range
  have bound : i + (c.n - i) = c.n := by omega
  generalize e : c.n - i = remaining at bound
  clear e range
  induction remaining generalizing s t i with
  | zero =>
    have last : i = c.n := by omega
    have endRight : i = d.n := last.trans same.n
    exact ⟨s, t, [], by simp [last], .nil _, .nil _, last ▸ left, endRight ▸ right⟩
  | succ n ih =>
    have fits : i < c.n := by omega
    have fitsRight : i < d.n := same.n ▸ fits
    obtain ⟨frontS, middleS⟩ := next_iteration left fits
    obtain ⟨frontT, middleT⟩ := next_iteration right fitsRight
    obtain ⟨u, v, rest, count, lastS, lastT, endS, endT⟩ := ih middleS middleT (by omega)
    have sameOne := iteration_public same left right fits
    refine ⟨u, v, iterationTrace s ++ rest, ?_, frontS.append lastS,
      sameOne.symm ▸ frontT.append lastT, endS, endT⟩
    rw [List.length_append, iteration_length, count]
    have order : c.n - i = (c.n - (i + 1)) + 1 := by omega
    simpa only [Nat.mul_succ, Nat.add_comm]

end Crypto.Kzg.ShiftVals.RISCV64
