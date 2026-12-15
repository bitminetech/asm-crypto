import Proofs.BlsG1AddSelect.Inputs
import Proofs.BlsG1AddSelect.RISCVPath

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG1AddSelect.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add (riscvSelectInstructions)
open Crypto.BlsG1Add.Standard.RISCV64 hiding Invocation layout scopeAt Ready Path probe_rights prepare_selector
  run_probes fill_setup_path loop_setup_path fill_path
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice)
open EthLib.Cryptography.Bls (G1 Fp)

def bodyLayout (s : CPU) : Layout := ⟨s.reg 10,s.reg 11,s.reg 12,s.reg 13⟩

def pool (base : Addr) : Region := ⟨base-3552#64,48⟩

def code (base : Addr) : Region := ⟨base,byteLength riscvSelectInstructions+2⟩

def bodyScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (code base).Contains p ∨ (pool base).Contains p ∨
    (∃ side, (pointRegion ((bodyLayout s).input side)).Contains p)
  exclusive p := (bodyLayout s).workspace.Contains p

structure BodyInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base+6#64
  placement : Placement base cpu
  codeValid : (code base).Valid
  poolValid : (pool base).Valid
  resources : Resources (bodyLayout cpu)
  workPool : (bodyLayout cpu).workspace.Disjoint (pool base)
  outPool : (pointRegion (bodyLayout cpu).out).Disjoint (pool base)
  workCode : (bodyLayout cpu).workspace.Disjoint (code base)
  outCode : (pointRegion (bodyLayout cpu).out).Disjoint (code base)
  stackAlignment : (cpu.reg 2).toNat % 16 = 0
  returnAlignment : (cpu.reg 1).toNat % 2 = 0
  inputAlignment : ∀ side, ((bodyLayout cpu).input side).toNat % 8 = 0
  outAlignment : (bodyLayout cpu).out.toNat % 8 = 0
  workAlignment : (bodyLayout cpu).work.toNat % 8 = 0
  readInput : ∀ side, ReadWindow (pointRegion ((bodyLayout cpu).input side)) cpu.mem
  readHead : ReadWindow (bodyLayout cpu).workHead cpu.mem
  readEnd : ReadWindow (bodyLayout cpu).workEnd cpu.mem
  readPool : ReadWindow (pool base) cpu.mem
  writeInfinity : WriteWindow (bodyLayout cpu).infinity cpu.mem
  writeOut : WriteWindow (pointRegion (bodyLayout cpu).out) cpu.mem
  one : (readWords cpu.mem (pool base).base).value = 2^384 % modulus
  permissions : ScopedPermissions (bodyScope base cpu) cpu.mem
  workspace : Workspace (bodyLayout cpu) cpu.mem

theorem probe_rights {base : Addr} (c : BodyInvocation base) (p : Probe) : ProbeRights p c.cpu := by
  have work (off : Nat) (aligned : off % 8 = 0) (fits : off+48 ≤ 432) (i : Fin 6) :
      (Access.read ((bodyLayout c.cpu).work+BitVec.ofNat 64 off+BitVec.ofNat 64 (8 * i.val)) .double).permitted c.cpu.mem = true := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Layout.workHead,Layout.workspace,slice,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      c.readHead (off+8*(i.val : Nat)) (by omega) (by change _ ≤ 432; have := i.isLt; omega)
  have source (side : Bool) (i : Fin 6) :
      (Access.read ((bodyLayout c.cpu).input side+96#64+BitVec.ofNat 64 (8*(i.val : Nat))) .double).permitted c.cpu.mem = true := by
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
    exact c.readInput side _ (by omega) (by change _ ≤ 144; have := i.isLt; omega)
  refine ⟨?_,?_⟩
  · intro i
    cases p
    · exact work 192 (by decide) (by decide) i
    · exact work 96 (by decide) (by decide) i
    · exact source true i
    · exact source false i
  · intro compare i
    cases p
    · exact work 240 (by decide) (by decide) i
    · exact work 144 (by decide) (by decide) i
    · cases compare
    · cases compare

structure Ready {base : Addr} (c : BodyInvocation base) (t : CPU) : Prop where
  rights : SelectionRights t
  counter : t.reg 7#5 = 18#64
  mask : Masks t (Probe.firstZero.answer c.cpu) (Probe.secondZero.answer c.cpu)
    (Probe.sameU.answer c.cpu) (Probe.sameS.answer c.cpu)
  first : t.reg 10#5 = (bodyLayout c.cpu).first
  second : t.reg 11#5 = (bodyLayout c.cpu).second
  output : t.reg 12#5 = (bodyLayout c.cpu).out
  work : t.reg 29#5 = (bodyLayout c.cpu).work
  stack : t.reg 2#5 = c.cpu.reg 2#5
  link : t.reg 1#5 = c.cpu.reg 1#5
  pc : t.pc = base+208#64
  frame : ∀ p, ¬(bodyLayout c.cpu).infinity.Contains p → t.mem.cells p = c.cpu.mem.cells p
  infinity : pointValue t.mem (bodyLayout c.cpu).work = coordinates (G1.zero : G1 Fp)

private theorem candidate_rights {base : Addr} (c : BodyInvocation base) {t : CPU}
    (first : t.reg 10#5 = (bodyLayout c.cpu).first) (second : t.reg 11#5 = (bodyLayout c.cpu).second)
    (out : t.reg 12#5 = (bodyLayout c.cpu).out) (work : t.reg 29#5 = (bodyLayout c.cpu).work)
    (keep : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted t.mem = true) : SelectionRights t := by
  have readHead (off : Nat) (aligned : off % 8 = 0) (fits : off+144 ≤ 432) (i : Fin 18) :
      (Access.read ((bodyLayout c.cpu).work+BitVec.ofNat 64 off+BitVec.ofNat 64 (8*(i.val : Nat))) .double).permitted t.mem = true := by
    apply keep
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    simpa only [Layout.workHead,Layout.workspace,slice,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      c.readHead (off+8*(i.val : Nat)) (by omega) (by change _ ≤ 432; have := i.isLt; omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k
    cases k <;> simp only [Candidate.address,first,second,work]
    · exact c.resources.inputs false
    · exact c.resources.inputs true
    · exact copy_point_valid c.resources 576 (by decide)
    · exact copy_point_valid c.resources 288 (by decide)
    · exact infinity_valid c.resources
  · rw [out]; exact c.resources.out
  · intro k
    cases k <;> simp only [Candidate.address,first,second,work,out]
    · exact c.resources.aliases false
    · exact c.resources.aliases true
    · exact .inl c.resources.outputAt
    · exact .inr (c.resources.out_after 288 (by decide))
    · exact .inr (by simpa using c.resources.out_after 0 (by decide))
  · intro k i
    cases k <;> simp only [Candidate.address,first,second,work]
    · exact keep _ (c.readInput false _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
    · exact keep _ (c.readInput true _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
    · exact keep _ (c.readEnd _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
    · exact readHead 288 (by decide) (by decide) i
    · simpa using readHead 0 (by decide) (by decide) i
  · intro i
    rw [out]
    exact keep _ (c.writeOut _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))

attribute [local irreducible] execute probeResult fillLoop

theorem prepare_selector {base : Addr} (c : BodyInvocation base) :
    Path base c.cpu (prepTrace c.cpu) (readyLoop c.cpu) ∧ Ready c (readyLoop c.cpu) := by
  let s := c.cpu
  obtain ⟨probe,keep,pc,mask⟩ := run_probes c.placement c.pc (probe_rights c)
  let start := fillStart s
  let build := filled s
  let done := readyLoop s
  have fillStartEffect : SetupFill (scanned s) start := setup_fill _
  have poolAddress : start.reg 29#5 = (pool base).base := by
    rw [fillStartEffect.pool,pc]
    change base+162#64-3714#64 = base-3552#64
    bv_omega
  have work : start.reg 30#5 = (bodyLayout c.cpu).work := fillStartEffect.dst.trans keep.work
  have fillInit := fill_setup_path (probe.keeps_placed c.placement) pc
  have before := probe.append fillInit
  have grants (a : Access) (prior : a.permitted c.cpu.mem = true) : a.permitted start.mem = true :=
    before.keeps_grant a prior
  have fillRights : FillRights start := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [poolAddress]; exact c.poolValid
    · rw [work]; exact infinity_valid c.resources
    · rw [work,poolAddress]
      exact fun p h => c.workPool p ⟨infinity_inside c.resources p h.1,h.2⟩
    · intro i
      rw [poolAddress]
      exact grants _ (c.readPool _ (by omega) (by change _ ≤ 48; have := i.isLt; omega))
    · intro i
      rw [work]
      exact grants _ (c.writeInfinity _ (by omega) (by change _ ≤ 144; have := i.isLt; omega))
  have atFill : start.pc = base+178#64 := by
    rw [fillStartEffect.pc,pc,BitVec.add_assoc]; rfl
  have path := fill_path (before.keeps_placed c.placement) atFill fillRights fillStartEffect.count 6 (by decide)
  have through := before.append path
  have filling : FillFacts start build 6 := fill_facts start fillRights fillStartEffect.count 6 (by decide)
  have atEnd : build.pc = base+204#64 := by
    rw [filling.pc,if_pos rfl,atFill,BitVec.add_assoc]; rfl
  have later := loop_setup_path (through.keeps_placed c.placement) atEnd
  have final := through.append later
  have last : SetupLoop build done := setup_loop _
  have retained (r : Reg) (a : r ≠ 7#5) (b : r ≠ 28#5) (d : r ≠ 29#5) (e : r ≠ 30#5) :
      done.reg r = (scanned s).reg r :=
    (last.stable r a d).trans ((filling.stable r a b d e).trans (fillStartEffect.stable r a d e))
  have first := (retained 10#5 (by decide) (by decide) (by decide) (by decide)).trans
    keep.first
  have second := (retained 11#5 (by decide) (by decide) (by decide) (by decide)).trans
    keep.second
  have output := (retained 12#5 (by decide) (by decide) (by decide) (by decide)).trans
    keep.result
  have cursor : done.reg 29#5 = (bodyLayout c.cpu).work :=
    last.ptr.trans ((filling.stable 13#5 (by decide) (by decide) (by decide) (by decide)).trans
      ((fillStartEffect.stable 13#5 (by decide) (by decide) (by decide)).trans keep.work))
  have keepMemory : ∀ p, ¬(pointRegion (bodyLayout c.cpu).work).Contains p → done.mem.cells p = s.mem.cells p := by
    intro p outside
    rw [last.memory]
    exact (fill_outside start fillRights fillStartEffect.count p (work.symm ▸ outside)).trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) (fillStartEffect.memory.trans keep.mem))
  have one : (readWords start.mem (start.reg 29#5)).value = 2^384%modulus := by
    rw [poolAddress,fillStartEffect.memory,keep.mem]
    exact c.one
  have zero : pointValue done.mem (bodyLayout c.cpu).work = coordinates (G1.zero : G1 Fp) := by
    rw [last.memory,← work,show build = fillLoop start 6 from rfl,
      infinity_value start fillRights fillStartEffect.count,one,Crypto.BlsG1Add.ARM64.infinity_coordinates]
  have place : done.pc = base+208#64 := by rw [last.pc,atEnd,BitVec.add_assoc]; rfl
  refine ⟨final,⟨candidate_rights c first second output cursor (fun a h => final.keeps_grant a h),
    last.count,⟨?_,?_,?_,?_⟩,first,second,output,cursor,?_,?_,place,keepMemory,zero⟩⟩
  · exact (retained 17#5 (by decide) (by decide) (by decide) (by decide)).trans mask.1
  · exact (retained 16#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.1
  · exact (retained 15#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.2.1
  · exact (retained 14#5 (by decide) (by decide) (by decide) (by decide)).trans mask.2.2.2
  · exact (retained 2#5 (by decide) (by decide) (by decide) (by decide)).trans keep.stack
  · exact (retained 1#5 (by decide) (by decide) (by decide) (by decide)).trans keep.link

def layout (s : CPU) : Layout := ⟨s.reg 10,s.reg 11,s.reg 12+576#64,s.reg 12⟩

theorem body_layout (s : CPU) : bodyLayout (selectorBody s) = layout s := by
  have f := selector_entry s
  change (⟨(selectorBody s).reg 10#5,(selectorBody s).reg 11#5,(selectorBody s).reg 12#5,
    (selectorBody s).reg 13#5⟩ : Layout) = ⟨s.reg 10#5,s.reg 11#5,s.reg 12#5+576#64,s.reg 12#5⟩
  rw [f.first,f.second,f.result,f.work]

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (code base).Contains p ∨ (pool base).Contains p ∨
    (∃ side, (pointRegion ((layout s).input side)).Contains p)
  exclusive p := (layout s).workspace.Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placement : Placement base cpu
  codeValid : (code base).Valid
  poolValid : (pool base).Valid
  resources : Resources (layout cpu)
  workPool : (layout cpu).workspace.Disjoint (pool base)
  outPool : (pointRegion (layout cpu).out).Disjoint (pool base)
  workCode : (layout cpu).workspace.Disjoint (code base)
  outCode : (pointRegion (layout cpu).out).Disjoint (code base)
  stackAlignment : (cpu.reg 2).toNat % 16 = 0
  returnAlignment : (cpu.reg 1).toNat % 2 = 0
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  readInput : ∀ side, ReadWindow (pointRegion ((layout cpu).input side)) cpu.mem
  readHead : ReadWindow (layout cpu).workHead cpu.mem
  readEnd : ReadWindow (layout cpu).workEnd cpu.mem
  readPool : ReadWindow (pool base) cpu.mem
  writeInfinity : WriteWindow (layout cpu).infinity cpu.mem
  writeOut : WriteWindow (pointRegion (layout cpu).out) cpu.mem
  one : (readWords cpu.mem (pool base).base).value = 2^384 % modulus
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  workspace : Workspace (layout cpu) cpu.mem

def Invocation.body {base : Addr} (c : Invocation base) : BodyInvocation base := by
  have f := selector_entry c.cpu
  refine ⟨selectorBody c.cpu,f.pc.trans (congrArg (·+6#64) c.pc),?_,c.codeValid,c.poolValid,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (selector_entry_path c.placement c.pc).keeps_placed c.placement
  · rw [body_layout]; exact c.resources
  · rw [body_layout]; exact c.workPool
  · rw [body_layout]; exact c.outPool
  · rw [body_layout]; exact c.workCode
  · rw [body_layout]; exact c.outCode
  · change ((selectorBody c.cpu).reg 2#5).toNat % 16 = 0
    rw [f.stack]; exact c.stackAlignment
  · change ((selectorBody c.cpu).reg 1#5).toNat % 2 = 0
    rw [f.link]; exact c.returnAlignment
  · rw [body_layout]; exact c.inputAlignment
  · rw [body_layout]; exact c.outAlignment
  · rw [body_layout]; exact c.workAlignment
  · rw [body_layout,f.memory]; exact c.readInput
  · rw [body_layout,f.memory]; exact c.readHead
  · rw [body_layout,f.memory]; exact c.readEnd
  · rw [f.memory]; exact c.readPool
  · rw [body_layout,f.memory]; exact c.writeInfinity
  · rw [body_layout,f.memory]; exact c.writeOut
  · rw [f.memory]; exact c.one
  · unfold bodyScope
    rw [body_layout,f.memory]
    exact c.permissions
  · rw [body_layout,f.memory]; exact c.workspace

end Crypto.BlsG1AddSelect.RISCV64
