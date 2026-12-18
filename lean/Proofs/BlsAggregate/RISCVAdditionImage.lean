import Proofs.BlsAggregate.RISCVParserImage

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Add (source inputValue inputSlot riscvReturnFetchSuffix)
open Crypto.BlsG2Add.RISCV64 (extent arithmeticPool poolRegion oneRegion ReadWindow WriteWindow stackRegion stack)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Uncompress.RISCV64 (read_region write_region)

def addShared (base x : Addr) := ∃ t : CPU, t.pc = base ∧
  ((∃ j, (extent t j).Contains x) ∨ (poolRegion t).Contains x ∨
    (∃ j, (arithmeticPool t j).Contains x) ∨ (oneRegion t).Contains x)

structure AddTables (base : Addr) (cpu : CPU) : Prop where
  placed : BlsG2Add.RISCV64.Placed cpu cpu
  poolValid : (poolRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  readArithmetic : ∀ op, ReadWindow (arithmeticPool cpu op) cpu.mem
  arithmeticModulus : ∀ op, readWords cpu.mem (arithmeticPool cpu op).base = modulusWords
  readPool : ReadWindow (poolRegion cpu) cpu.mem
  oneValid : (oneRegion cpu).Valid
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384%modulus
  modulusMatches : readWords cpu.mem (poolRegion cpu).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength BlsG2Add.riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

structure AdditionImage (base : Addr) (o : CPU) : Prop where
  away : ∀ x, addShared base x → ¬(layoutAt o).area.Contains x
  tables : ∀ t, AtImage base (addShared base) o t → AddTables base t

theorem Rights.add (a : Rights o) (img : AdditionImage (Child.add.receiver o.pc) o)
    (run : Reached o s) (r : Summing o i p q s) :
    ∃ c : BlsG2Add.RISCV64.Caller (Child.add.receiver o.pc), c.cpu = s := by
  let f := layoutAt o
  let first := side i
  have g := a.placed.good
  have dest : (BlsG2Add.RISCV64.layout s).destination = f.address (!first) := r.dest
  have output : pointRegion (BlsG2Add.RISCV64.layout s).destination = f.buffer (!first) := by
    rw [Stack.buffer_eq,dest];rfl
  have src (b : Bool) : source (BlsG2Add.RISCV64.layout s) b = if b then f.low + 288#64 else f.address first := by
    cases b
    · exact r.first
    · exact r.second
  have inputs (b : Bool) : pointRegion (source (BlsG2Add.RISCV64.layout s) b) = if b then f.point else f.buffer first := by
    rw [src,Stack.point_eq,Stack.buffer_eq]
    cases b <;> rfl
  have sourceIn (b : Bool) (x) (hit : (pointRegion (source (BlsG2Add.RISCV64.layout s) b)).Contains x) :
      f.workspace.Contains x := by
    rw [inputs] at hit
    cases b
    · exact g.buffer_inside first x hit
    · exact g.point_inside x hit
  have resultIn (x) (hit : (pointRegion (BlsG2Add.RISCV64.layout s).destination).Contains x) : f.workspace.Contains x :=
    g.buffer_inside (!first) x (by rw [← output];exact hit)

  have child (x) (hit : (stackRegion s).Contains x) : f.callee.Contains x := by
    change (Crypto.HMACSHA256.stackRegion (s.reg 2#5) 2064).Contains x at hit
    rw [r.regs.stack] at hit
    exact g.localStack 2064 (by change 2064 ≤ 2624;decide) _ hit
  have stk x (hit : (stackRegion s).Contains x) (z : addShared (Child.add.receiver o.pc) x) :=
    img.away _ z (g.child_inside _ (child _ hit))
  have out x (hit : (pointRegion (BlsG2Add.RISCV64.layout s).destination).Contains x)
      (z : addShared (Child.add.receiver o.pc) x) := img.away _ z (a.inside _ (resultIn _ hit))
  have c := img.tables s (a.image img.away run r.entry r.regs.stack r.data.acc.stable)
  have sv : (stackRegion s).Valid := by
    change (Crypto.HMACSHA256.stackRegion (s.reg 2#5) 2064).Valid
    rw [r.regs.stack]
    exact (a.child (n := 2064) (by decide)).1
  have sa : (stackRegion s).base.toNat % 8 = 0 := by
    change (s.reg 2#5 - 2064#64).toNat % 8 = 0
    rw [r.regs.stack,BitVec.toNat_sub_of_le (by
      exact Nat.le_trans (by decide : 2064 ≤ 2624) g.child_room)]
    have := a.low
    have limit : 2624 ≤ (layoutAt o).low.toNat := g.child_room
    change ((layoutAt o).low.toNat - 2064) % 8 = 0
    omega
  have valid (b : Bool) : (pointRegion (source (BlsG2Add.RISCV64.layout s) b)).Valid := by
    rw [inputs]
    cases b
    · exact g.buffer_valid _
    · exact a.pointValid
  have align (b : Bool) : (source (BlsG2Add.RISCV64.layout s) b).toNat % 8 = 0 := by
    rw [src]
    cases b
    · exact a.buffer _
    · have h := a.point
      rw [Stack.point_eq] at h
      exact h
  have outValid : (pointRegion (BlsG2Add.RISCV64.layout s).destination).Valid := by
    rw [output];exact g.buffer_valid _
  have outAlign : (BlsG2Add.RISCV64.layout s).destination.toNat % 8 = 0 := by
    rw [dest];exact a.buffer _
  refine ⟨{
    cpu := s, pc := r.entry, placed := c.placed
    stackValid := sv, sourceValid := valid, outputValid := outValid
    disjoint := ?_
    stackSource := fun b x h => g.callee_workspace x ⟨child _ h.1,sourceIn b _ h.2⟩
    stackOutput := fun x h => g.callee_workspace x ⟨child _ h.1,resultIn _ h.2⟩
    stackCode := fun j x h => stk x h.1 ⟨s,r.entry,.inl ⟨j,h.2⟩⟩
    stackPool := fun x h => stk x h.1 ⟨s,r.entry,.inr (.inl h.2)⟩
    stackArithmetic := fun j x h => stk x h.1 ⟨s,r.entry,.inr (.inr (.inl ⟨j,h.2⟩))⟩
    stackOne := fun x h => stk x h.1 ⟨s,r.entry,.inr (.inr (.inr h.2))⟩
    outCode := fun j x h => out x h.1 ⟨s,r.entry,.inl ⟨j,h.2⟩⟩
    outPool := fun x h => out x h.1 ⟨s,r.entry,.inr (.inl h.2)⟩
    outArithmetic := fun j x h => out x h.1 ⟨s,r.entry,.inr (.inr (.inl ⟨j,h.2⟩))⟩
    outOne := fun x h => out x h.1 ⟨s,r.entry,.inr (.inr (.inr h.2))⟩
    poolValid := c.poolValid
    codeValid := c.codeValid
    arithmeticValid := c.arithmeticValid
    readArithmetic := c.readArithmetic
    arithmeticModulus := c.arithmeticModulus
    readPool := c.readPool
    oneValid := c.oneValid
    readOne := c.readOne
    oneMatches := c.oneMatches
    modulusMatches := c.modulusMatches
    inverseMatches := c.inverseMatches
    fetchSuffix := c.fetchSuffix

    readSource := fun b off al fit => read_region s.mem _ (valid b)
      (fun x h => run.read (a.stackRead x (a.inside _ (sourceIn b _ h)))) .double off fit (align b) al
    readStack := fun off al fit => read_region s.mem _ sv
      (fun x h => run.read (a.stackRead x (g.child_inside _ (child _ h)))) .double off fit sa al
    writeStack := fun off al fit => write_region s.mem _ sv
      (fun x h => run.write (a.stackWrite x (g.child_inside _ (child _ h)))) .double off fit sa al
    writeOutput := fun off al fit => write_region s.mem _ outValid
      (fun x h => run.write (a.stackWrite x (a.inside _ (resultIn _ h)))) .double off fit outAlign al
    stackAligned := by change (s.reg 2#5).toNat % 16 = 0;rw [r.regs.stack];exact a.stack
    returnAligned := by change (s.reg 1#5).toNat % 2 = 0;rw [r.link];exact a.linkAt 206 (by decide)
    sourceAligned := align, outputAligned := outAlign
    canonical := ?_
  },rfl⟩
  · intro b
    rw [inputs,output]
    cases b
    · exact fun x h => g.opposite first x ⟨h.2,h.1⟩
    · exact fun x h => g.point_buffer (!first) x ⟨h.2,h.1⟩
  · intro b j
    unfold inputValue inputSlot
    rw [src]
    cases b
    · exact r.data.acc.value.canonical j
    · exact r.data.next.canonical j

#print axioms Rights.add

end Crypto.BlsAggregate.RISCV64
