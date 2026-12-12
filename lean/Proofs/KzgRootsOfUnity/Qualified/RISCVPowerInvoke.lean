import Proofs.KzgRootsOfUnity.Qualified.RISCVConvert

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same modulusArea)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure PowerArgs (s t : CPU) (base : Addr) (order : Nat) : Prop where
  pc : t.pc = powerBase base
  link : t.reg 1#5 = base + 0x98#64
  stack : t.reg 2#5 = locals s
  output : t.reg 12#5 = locals s + 32#64
  input : t.reg 10#5 = s.reg 11#5
  exponentPtr : t.reg 11#5 = locals s
  generatorValue : (readLimbs t.mem (s.reg 11#5)).value = encodeValue generator
  exponentValue : ∀ i : Fin 4, t.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (exponent order)).word i.val

private theorem power_area (base : Addr) (r : Crypto.Kzg.FrPow.RISCV64.Routine) :
    Crypto.Kzg.FrPow.RISCV64.codeArea (powerBase base) r = codeArea base (powerRoutine r) := by
  unfold Crypto.Kzg.FrPow.RISCV64.codeArea codeArea
  rw [← routine_placed]
  cases r <;> rfl

private theorem aligned_routine {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order)
    (r : Crypto.Kzg.FrPow.RISCV64.Routine) :
    (r.address (powerBase base)).toNat % 2 = 0 := by
  rw [← routine_placed]
  have aligned8 : ((powerRoutine r).address base).toNat % 8 = 0 := by
    cases r <;> exact add_aligned_8 c.codeAligned (by decide +kernel)
  omega

set_option maxHeartbeats 1800000 in
theorem power_invocation {base : Addr} {s t : CPU} {order : Nat}
    (c : ScopedInvocation base s order) {events : List (List Access)}
    (path : LinkedReplay base s events t) (args : PowerArgs s t base order) :
    ∃ pow : Crypto.Kzg.FrPow.RISCV64.Invocation (powerBase base)  , pow.cpu = t := by
  let stack := Crypto.Kzg.FrPow.RISCV64.totalStack t
  let left := Crypto.Kzg.FrPow.RISCV64.sourceArea t
  let out := Crypto.Kzg.FrPow.RISCV64.resultArea t
  let exp := Crypto.Kzg.FrPow.RISCV64.exponentInput t
  let one := powerOnePool base
  let pool := modulusArea (powerBase base)
  have poolPlace : pool = multiplyPool base := by
    unfold pool modulusArea multiplyPool
    rw [← routine_placed]
    rfl
  have oneListed : one ∈ constants base s := by simp [one, constants]
  have poolListed : pool ∈ constants base s := by rw [poolPlace]; simp [constants]
  have stackPlace : stack = regionSlice (stackArea s) 0 288 := by
    change (⟨t.reg 2#5 - 288#64, 288⟩ : Region) = _
    rw [args.stack]
    exact power_stack_slice s
  have leftPlace : left = element (s.reg 11#5) 0 := by
    change (⟨t.reg 10#5, 32⟩ : Region) = _
    rw [args.input]
    simp [element, outputRegion, regionSlice]
  have outPlace : out = regionSlice (stackArea s) 320 32 := by
    change (⟨t.reg 12#5, 32⟩ : Region) = _
    rw [args.output]
    exact point_slice s
  have expPlace : exp = regionSlice (stackArea s) 288 32 := by
    change (⟨t.reg 11#5, 32⟩ : Region) = _
    rw [args.exponentPtr]
    exact exponent_slice s
  have stackIn : ∀ p, stack.Contains p → (stackArea s).Contains p := by
    rw [stackPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 0 + 288 ≤ 480; decide)
  have outIn : ∀ p, out.Contains p → (stackArea s).Contains p := by
    rw [outPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
  have expIn : ∀ p, exp.Contains p → (stackArea s).Contains p := by
    rw [expPlace]
    exact regionSlice_inside _ _ _ c.stack_valid (by change 288 + 32 ≤ 480; decide)
  have orderPos : 0 < order := by
    obtain ⟨k, _, _, rfl⟩ := c.validOrder
    exact Nat.two_pow_pos k
  have leftIn : ∀ p, left.Contains p → (tableArea s order).Contains p := by
    rw [leftPlace]
    exact fun _ h => element_contains c.tableValid orderPos h
  have leftValid : left.Valid := by
    rw [leftPlace]
    exact element_valid c.tableValid orderPos
  have stackLeft : stack.Disjoint left := disjoint_subsets c.stackTable stackIn leftIn
  have local_align : (locals s).toNat % 8 = 0 := by have := locals_aligned c.toInvocation; omega
  have leftAlign : left.base.toNat % 8 = 0 := by
    change (t.reg 10#5).toNat % 8 = 0
    rw [args.input]
    exact c.tableAlign
  have code := path.keeps_code c.code
  have linkedBytes (r : Crypto.Kzg.FrPow.RISCV64.Routine) :=
    code.bytes (powerRoutine r)
  refine ⟨{
    cpu := t
    pc := args.pc
    code := ?_
    codeValid := fun r => (power_area base r).symm ▸ c.codeValid (powerRoutine r)
    exec := ?_
    codeAlignment := aligned_routine c.toInvocation
    stackAvailable := by rw [args.stack]; exact locals_available c.toInvocation
    stackAligned := by rw [args.stack]; exact locals_aligned c.toInvocation
    returnAligned := by
      rw [args.link, BitVec.toNat_add]
      change ((base.toNat + 152) % 2 ^ 64) % 2 = 0
      have := c.codeAligned
      omega
    sourceExtent := leftValid
    resultExtent := by
      change out.Valid
      rw [outPlace]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
    sourceAligned := leftAlign
    resultAligned := by
      change out.base.toNat % 8 = 0
      change (t.reg 12#5).toNat % 8 = 0
      rw [args.output]
      exact add_aligned_8 local_align (by decide)
    sourceRead := fun p h => path.keeps_readable p 1 (c.tableRead p (leftIn p h))
    resultWrite := fun p h => (path.keeps_writable p 1).trans (c.stackWrite p (outIn p h))
    stackRead := fun p h => path.keeps_readable p 1 (c.stackRead p (stackIn p h))
    stackWrite := fun p h => (path.keeps_writable p 1).trans (c.stackWrite p (stackIn p h))
    stackSource := stackLeft
    stackResult := by
      change stack.Disjoint out
      rw [stackPlace, outPlace]
      exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 320 + 32 ≤ 480; decide)
    exponentExtent := ?_
    exponentAligned := by
      change (t.reg 11#5).toNat % 8 = 0
      rw [args.exponentPtr]
      exact local_align
    exponentRead := fun p h => path.keeps_readable p 1 (c.stackRead p (expIn p h))
    stackExponent := ?_
    oneExtent := c.poolValid _ oneListed
    oneAligned := ?_
    oneRead := fun p h => path.keeps_readable p 1 (c.poolRead _ oneListed p h)
    oneMatch := ?_
    stackOne := disjoint_subsets (c.stackPool _ oneListed) stackIn (fun _ h => h)
    poolExtent := c.poolValid _ poolListed
    poolAligned := ?_
    poolRead := fun p h => path.keeps_readable p 1 (c.poolRead _ poolListed p h)
    modulusMatch := ?_
    inverseMatch := ?_
    stackPool := disjoint_subsets (c.stackPool _ poolListed) stackIn (fun _ h => h)
    canonical := by
      change (readLimbs t.mem (t.reg 10#5)).value < _
      rw [args.input, args.generatorValue]
      exact encoded_canonical generator
    sourceResult := fun p h => c.stackTable p ⟨outIn p h.2, leftIn p h.1⟩
    exponentResult := by
      change exp.Disjoint out
      rw [expPlace, outPlace]
      exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 320 + 32 ≤ 480; decide)
    stackCode := fun r => (power_area base r).symm ▸ disjoint_subsets (c.stackCode (powerRoutine r)) stackIn (fun _ h => h)
    resultCode := fun r => (power_area base r).symm ▸ disjoint_subsets (c.stackCode (powerRoutine r)) outIn (fun _ h => h)
    resultOne := disjoint_subsets (c.stackPool _ oneListed) outIn (fun _ h => h)
    resultPool := disjoint_subsets (c.stackPool _ poolListed) outIn (fun _ h => h)
  }, rfl⟩
  · constructor
    · intro r
      rw [← routine_placed]
      cases r <;> exact linkedBytes _
    · intro r i within
      rw [← routine_placed]
      cases r <;> exact code.readOnly _ i within
  · intro r
    change t.mem.canExec (Crypto.Kzg.FrPow.RISCV64.codeArea (powerBase base) r).base
      (Crypto.Kzg.FrPow.RISCV64.codeArea (powerBase base) r).bytes = true
    rw [power_area]
    unfold Arm64.Memory.canExec
    rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permission (·.x)]
    exact c.exec _
  · change exp.Valid
    rw [expPlace]
    exact regionSlice_valid _ _ _ c.stack_valid (by change 288 + 32 ≤ 480; decide)
  · change stack.Disjoint exp
    rw [stackPlace, expPlace]
    exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide) (by change 288 + 32 ≤ 480; decide)
  · change one.base.toNat % 8 = 0
    unfold one powerOnePool Crypto.Kzg.FrPow.RISCV64.linkedOne
    exact add_aligned_8 (add_aligned_8 c.codeAligned (by decide +kernel)) (by decide +kernel)
  · change readLimbs t.mem one.base = _
    rw [block_read_same one (c.poolValid _ oneListed) (by change 32 ≤ 32; decide) (c.pool_cell path oneListed)]
    exact c.powerOne
  · change pool.base.toNat % 8 = 0
    rw [poolPlace]
    exact add_aligned_8 (add_aligned_8 c.codeAligned (by decide +kernel)) (by decide +kernel)
  · change readLimbs t.mem pool.base = _
    rw [block_read_same pool (c.poolValid _ poolListed) (by change 32 ≤ 40; decide) (c.pool_cell path poolListed), poolPlace]
    exact c.modulus
  · change t.mem.read64 (pool.base + 32#64) = _
    rw [show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl,
      c.pool_word path poolListed 32 (by change 32 + 8 ≤ 40; decide), poolPlace]
    exact c.inverse

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
