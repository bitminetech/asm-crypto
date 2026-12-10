import Proofs.BlsG1Add.RISCVStandardStart
import Proofs.BlsG1Double.RISCVStandardEqual
import Proofs.BlsFp6Mul.RISCVOperands
import Proofs.BlsFp6Mul.RISCVMulChild

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec restricted_read8
  restricted_read64 default_view_read_words restore_replay restrict_reads restrict_writes)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure AtDouble {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Image.double.addr c.cpu
  first : s.reg 9 = (layout c.cpu).first
  second : s.reg 18 = (layout c.cpu).second
  output : s.reg 19 = (layout c.cpu).destination
  stack : s.reg 2 = (layout c.cpu).work
  dst : s.reg 11 = (layout c.cpu).work+288#64
  src : s.reg 10 = (layout c.cpu).first
  link : s.reg 1 = c.cpu.pc+380#64
  placed : Placed c.cpu s
  pool : Pools c.cpu s
  windows : ∀ op, Windows (layout c.cpu) (poolRegion c.cpu op) s.mem
  prior : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  canonical : ∀ i, inputValue (layout c.cpu) s.mem false i < modulus

def nestedScope (s : CPU) := BlsG1Double.Standard.RISCV64.scopeAt s

private theorem nested_stack {base : Addr} (c : Invocation base) {s : CPU} (entry : AtDouble c s) :
    BlsG1Double.Standard.RISCV64.stackRegion s = slice (stackRegion c.cpu) 0 672 := by
  change Region.mk (s.reg 2-672#64) 672 = _
  rw [entry.stack]
  have eq (x : Addr) : x-832#64-672#64 = x-1504#64+0#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 672) (eq (c.cpu.reg 2))

private theorem nested_output {base : Addr} (c : Invocation base) {s : CPU} (entry : AtDouble c s) :
    pointRegion (BlsG1Double.Standard.RISCV64.layout s).destination = slice (stackRegion c.cpu) 960 144 := by
  change Region.mk (s.reg 11) 144 = _
  rw [entry.dst]
  have eq (x : Addr) : x-832#64+288#64 = x-1504#64+960#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 144) (eq (c.cpu.reg 2))

private theorem nested_pool {base : Addr} (c : Invocation base) {s : CPU} (entry : AtDouble c s) (op : Operation) :
    BlsG1Double.Standard.RISCV64.poolRegion s op = poolRegion c.cpu op := by
  cases op <;> simp only [BlsG1Double.Standard.RISCV64.poolRegion, poolRegion] <;> rw [entry.pc] <;> simp only [Image.addr,
    Crypto.BlsG1Add.StandardImage.riscvDoubleDelta, BitVec.add_assoc] <;> rfl

private theorem shifted_base (i : Nat) (n : Nat) (r : Region) (j : Nat) :
    (slice r i n).base + BitVec.ofNat 64 j = r.base + BitVec.ofNat 64 (i+j) := by
  simp [slice,BitVec.ofNat_add,BitVec.add_assoc]

private theorem read_slice {m : Memory} {r : Region} (read : ReadWindow r m) (i n : Nat)
    (align : i % 8 = 0) (fits : i+n ≤ r.bytes) : ReadWindow (slice r i n) m := by
  intro j a b
  rw [shifted_base]
  exact read _ (by omega) (by change _ ≤ n at b; omega)

private theorem write_slice {m : Memory} {r : Region} (write : WriteWindow r m) (i n : Nat)
    (align : i % 8 = 0) (fits : i+n ≤ r.bytes) : WriteWindow (slice r i n) m := by
  intro j a b
  rw [shifted_base]
  exact write _ (by omega) (by change _ ≤ n at b; omega)

noncomputable def double_invocation {base : Addr} (c : Invocation base) {s : CPU} (entry : AtDouble c s) :
    BlsG1Double.Standard.RISCV64.Invocation (Image.double.addr c.cpu) := by
  let sc := nestedScope s
  let localCPU := view sc s
  have addr (j : BlsG1Double.Standard.RISCV64.Image) : j.addr localCPU = (childImage j).addr c.cpu := by
    change j.addr s = _
    have pc : (doubleOrigin c.cpu).pc = s.pc := entry.pc.symm
    have aff : j.addr (doubleOrigin c.cpu) = j.addr s := by cases j <;> simp only [BlsG1Double.Standard.RISCV64.Image.addr, pc]
    exact aff.symm.trans (child_address c.cpu j).symm
  have extentEq (j : BlsG1Double.Standard.RISCV64.Image) :
      BlsG1Double.Standard.RISCV64.extent localCPU j = extent c.cpu (childImage j) := by
    unfold BlsG1Double.Standard.RISCV64.extent extent
    rw [addr]
    cases j <;> rfl
  have stack : BlsG1Double.Standard.RISCV64.stackRegion localCPU = slice (stackRegion c.cpu) 0 672 :=
    by change BlsG1Double.Standard.RISCV64.stackRegion s = _; exact nested_stack c entry
  have out : pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).destination =
      slice (stackRegion c.cpu) 960 144 := by
    change pointRegion (BlsG1Double.Standard.RISCV64.layout s).destination = _
    exact nested_output c entry
  have src : (BlsG1Double.Standard.RISCV64.layout localCPU).source = (layout c.cpu).first := entry.src
  have pool (op : Operation) : BlsG1Double.Standard.RISCV64.poolRegion localCPU op = poolRegion c.cpu op := by
    change BlsG1Double.Standard.RISCV64.poolRegion s op = _
    exact nested_pool c entry op
  have nestedV : (BlsG1Double.Standard.RISCV64.stackRegion localCPU).Valid := by
    rw [stack]
    exact slice_valid _ 0 672 c.stackValid (by change 672 ≤ 1504; decide) (by decide)
  have outV : (pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).destination).Valid := by
    rw [out]
    exact slice_valid _ 960 144 c.stackValid (by change 1104 ≤ 1504; decide) (by decide)
  have sourceV : (pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).source).Valid := by
    rw [src]
    exact c.sourceValid false
  have within {p : Addr} (h : (BlsG1Double.Standard.RISCV64.stackRegion localCPU).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [stack] at h
    exact slice_inside _ 0 672 c.stackValid (by change 672 ≤ 1504; decide) (by decide) _ h
  have outWithin {p : Addr} (h : (pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).destination).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [out] at h
    exact slice_inside _ 960 144 c.stackValid (by change 1104 ≤ 1504; decide) (by decide) _ h
  have apart : (pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).destination).Disjoint
      (pointRegion (BlsG1Double.Standard.RISCV64.layout localCPU).source) := by
    intro p h
    exact c.stackSource false p ⟨outWithin h.1, by change (pointRegion (layout c.cpu).first).Contains p; rw [← src]; exact h.2⟩
  refine {
    cpu := localCPU
    pc := entry.pc
    placed := ?_
    permissions := restricted_scope sc s.mem
    sourceValid := sourceV
    outputValid := outV
    stackValid := nestedV
    poolValid := fun op => (pool op).symm ▸ c.poolValid op
    codeValid := fun j => (extentEq j).symm ▸ c.codeValid (childImage j)
    stackSource := ?_
    stackOutput := ?_
    stackPool := fun op p h => c.stackPool op p ⟨within h.1,pool op ▸ h.2⟩
    stackCode := fun j p h => c.stackCode (childImage j) p ⟨within h.1,extentEq j ▸ h.2⟩
    outPool := fun op p h => c.stackPool op p ⟨outWithin h.1,pool op ▸ h.2⟩
    outCode := fun j p h => c.stackCode (childImage j) p ⟨outWithin h.1,extentEq j ▸ h.2⟩
    aliases := .inr apart
    readSource := ?_
    readStack := ?_
    readPool := ?_
    writeStack := ?_
    writeOutput := ?_
    stackAligned := ?_
    returnAligned := ?_
    sourceAligned := src.symm ▸ c.sourceAligned false
    outputAligned := ?_
    canonical := ?_
    modulusMatches := ?_
    inverseMatches := ?_
  }
  · refine ⟨?_,?_,?_⟩
    · intro j i fit
      rw [addr]
      change UInt8.ofBitVec ((restrictMem sc s.mem).read8 ((childImage j).addr c.cpu + BitVec.ofNat 64 i)) = _
      rw [restricted_read8]
      cases j <;> exact entry.placed.image (childImage _) i fit
    · intro j
      have held (i : Nat) (fit : i < byteLength j.bytes+2) :
          sc.protected (j.addr localCPU + BitVec.ofNat 64 i) :=
        .inl (.inl ⟨j,caller_region_contains_offset _
          ((extentEq j).symm ▸ c.codeValid (childImage j)) i fit⟩)
      rw [view_mem,restricted_exec held,addr]
      cases j <;> exact entry.placed.exec (childImage _)
    · intro j
      rw [addr]
      exact entry.placed.even (childImage j)
  · intro p h
    exact c.stackSource false p ⟨within h.1, by change (pointRegion (layout c.cpu).first).Contains p; rw [← src]; exact h.2⟩
  · rw [stack,out]
    exact slices_disjoint _ 0 672 960 144 c.stackValid (by decide) (by change 1104 ≤ 1504; decide) (by decide) (by decide)
  · refine restrict_reads sourceV ?_ (fun p hit => .inl (.inr (.inr ⟨hit,fun h => apart p ⟨h,hit⟩⟩)))
    rw [src]
    exact (entry.windows .mul).sourceRead false
  · refine restrict_reads nestedV ?_ (fun _ h => .inr (.inr h))
    rw [stack]
    exact read_slice (fun i a h => entry.prior _ (c.readStack i a h)) _ _
      (by decide) (by change 672 ≤ 1504; decide)
  · intro op
    refine restrict_reads ((pool op).symm ▸ c.poolValid op) ?_ (fun _ h => .inl (.inr (.inl ⟨op,h⟩)))
    rw [pool]
    exact (entry.windows op).table
  · refine restrict_writes nestedV ?_ (fun _ h => .inr h)
    rw [stack]
    exact write_slice (fun i a h => entry.prior _ (c.writeStack i a h)) _ _
      (by decide) (by change 672 ≤ 1504; decide)
  · refine restrict_writes outV ?_ (fun _ h => .inl h)
    rw [out]
    exact write_slice (fun i a h => entry.prior _ (c.writeStack i a h)) _ _
      (by decide) (by change 1104 ≤ 1504; decide)
  · change (s.reg 2).toNat % 16 = 0
    rw [entry.stack]
    have known := c.stackAligned
    change (c.cpu.reg 2-832#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · change (s.reg 1).toNat % 2 = 0
    rw [entry.link,BitVec.toNat_add]
    change (c.cpu.pc.toNat + 380) % 2^64 % 2 = 0
    have known := c.placed.even .wrapper
    change c.cpu.pc.toNat % 2 = 0 at known
    omega
  · change (s.reg 11).toNat % 8 = 0
    rw [entry.dst]
    have known := c.stackAligned
    change ((c.cpu.reg 2-832#64)+288#64).toNat % 8 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · intro i
    change (BlsFpNeg.ARM64.readWords localCPU.mem
      ((BlsG1Double.Standard.RISCV64.layout localCPU).source+BitVec.ofNat 64 (48 * (Fin.val i)))).value < modulus
    rw [src,view_mem,default_view_read_words]
    exact entry.canonical i
  · intro op
    rw [pool,view_mem,default_view_read_words]
    exact entry.pool.words op
  · rw [pool,view_mem,restricted_read64]
    exact entry.pool.inverse

private theorem restore_path {scope : BorrowScope} {origin small out : CPU}
    {events : List (List Access)} (run : Path origin small events out) (real : CPU)
    (before : small = view scope real) :
    ∃ t, Path origin real events t ∧ out = view scope t ∧
      ∀ p, ¬scope.exclusive p → t.mem.cells p = real.mem.cells p := by
  induction run generalizing real with
  | nil => exact ⟨real,.nil _,before,fun _ _ => rfl⟩
  | segment image head _ ih =>
    obtain ⟨mid, first, eq, changed⟩ := restore_replay head real before
    obtain ⟨t,last,viewEq,remainder⟩ := ih mid eq
    exact ⟨t,.segment image first last,viewEq,fun p away => (remainder p away).trans (changed p away)⟩

structure DoubleDone {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  pc : t.pc = c.cpu.pc+380#64
  stack : t.reg 2 = (layout c.cpu).work
  first : t.reg 9 = (layout c.cpu).first
  second : t.reg 18 = (layout c.cpu).second
  output : t.reg 19 = (layout c.cpu).destination
  value : BlsG1Double.pointValue t.mem ((layout c.cpu).work+288#64) =
    BlsG1Double.reference (BlsG1Double.readPoint s.mem (layout c.cpu).first)
  frame : ∀ p, ¬(slice (stackRegion c.cpu) 0 672).Contains p →
    ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p → t.mem.cells p = s.mem.cells p

private theorem view_point (s : CPU) (sc : BorrowScope) (a : Addr) :
    BlsG1Double.readPoint (view sc s).mem a = BlsG1Double.readPoint s.mem a := by
  unfold BlsG1Double.readPoint
  simp only [view_mem, default_view_read_words]

private theorem view_point_value (s : CPU) (sc : BorrowScope) (a : Addr) :
    BlsG1Double.pointValue (view sc s).mem a = BlsG1Double.pointValue s.mem a := by
  unfold BlsG1Double.pointValue BlsFp2Mul.fieldValue
  simp only [view_mem, default_view_read_words]

theorem run_double {base : Addr} (c : Invocation base) {s : CPU} (entry : AtDouble c s) :
    ∃ t events, Path c.cpu s events t ∧ DoubleDone c s t ∧
      ∃ (child : BlsG1Double.Standard.RISCV64.Invocation (Image.double.addr c.cpu)) (small : CPU),
        child.cpu = view (nestedScope s) s ∧ BlsG1Double.Standard.RISCV64.Transcript child small events := by
  let child := double_invocation c entry
  obtain ⟨small,events,run,trace,result⟩ := BlsG1Double.Standard.RISCV64.serial child
  have locations (image : BlsG1Double.Standard.RISCV64.Image) : image.addr child.cpu = image.addr (doubleOrigin c.cpu) := by
    have p : child.cpu.pc = (doubleOrigin c.cpu).pc := child.pc
    cases image <;> simp only [BlsG1Double.Standard.RISCV64.Image.addr,p]
  have childPath : ∀ {start finish : CPU} {e : List (List Access)},
      BlsG1Double.Standard.RISCV64.Path child.cpu start e finish → Path c.cpu start e finish := by
    intro start finish e walk
    induction walk with
    | nil => exact .nil _
    | @segment curr mid out lead es image before rest ih =>
      have exactAddress : (childImage image).addr c.cpu = image.addr child.cpu :=
        (child_address c.cpu image).trans (locations image).symm
      have head : Replay (childImage image).bytes ((childImage image).addr c.cpu) curr lead mid := by
        rw [exactAddress]
        cases image <;> exact before
      exact .segment (childImage image) head ih
  obtain ⟨t,path,viewEq,unchanged⟩ := restore_path (childPath run) s
    (show child.cpu = view (nestedScope s) s from rfl)
  have outPoint := result.value
  change BlsG1Double.pointValue small.mem (s.reg 11) = BlsG1Double.reference
    (BlsG1Double.readPoint (view (nestedScope s) s).mem (s.reg 10)) at outPoint
  rw [viewEq,view_point_value,view_point,entry.dst,entry.src] at outPoint
  have restored (i : Fin 13) : t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    have same := result.caller.saved i
    rw [viewEq] at same
    exact same
  have pc : t.pc = s.reg 1 := by
    have same := result.caller.pc
    rw [viewEq] at same
    exact same
  have stack : t.reg 2 = s.reg 2 := by
    have same := result.caller.sp
    rw [viewEq] at same
    exact same
  refine ⟨t,events,path,⟨pc.trans entry.link,stack.trans entry.stack,
    (restored 2).trans entry.first,(restored 3).trans entry.second,(restored 4).trans entry.output,outPoint,?_⟩,
    child,small,rfl,trace⟩
  intro p stack output
  apply unchanged
  intro hit
  rcases hit with dst | stk
  · apply output
    change (pointRegion (s.reg 11)).Contains p at dst
    rwa [entry.dst] at dst
  · apply stack
    change (BlsG1Double.Standard.RISCV64.stackRegion s).Contains p at stk
    rwa [nested_stack c entry] at stk

end Crypto.BlsG1Add.Standard.RISCV64
