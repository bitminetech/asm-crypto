import Proofs.BlsAggregate.X86Space
import Proofs.BlsG2Uncompress.ARMLocalMemory

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2Add (source inputValue inputSlot projections generic)
open Crypto.BlsG2Add.X86_64 (imageRegion arithmeticPool poolRegion oneRegion
  layout stackRegion linkRegion CanRead calleeAddress resume)
open Crypto.BlsG2Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def addShared (base x : Val) :=
  (∃ s : Cpu, s.rip = base ∧ ∃ j, (imageRegion s j).Contains x) ∨
  (∃ op, (arithmeticPool base op).Contains x) ∨ (oneRegion base).Contains x

structure AdditionImage (base : Val) (o : Cpu) (a : Authority) : Prop where
  code : ∀ s : Cpu, s.rip = base → ∀ j : BlsG2Add.X86_64.Image, loaded j.bytes (j.addr s) o
  codeValid : ∀ s : Cpu, s.rip = base → ∀ j, (imageRegion s j).Valid
  executeCode : ∀ s : Cpu, s.rip = base → ∀ j : BlsG2Add.X86_64.Image, ∀ i < byteLength j.bytes,
    canonical (j.addr s + BitVec.ofNat 64 i) = true ∧ a.executable (j.addr s + BitVec.ofNat 64 i)
  apart : ∀ x, (layoutAt o).area.Contains x → ¬addShared base x
  arithmeticValid : ∀ j, (arithmeticPool base j).Valid
  readArithmetic : ∀ j, CanRead (arithmeticPool base j) a
  arithmeticModulus : ∀ j, readWords (byteView o.mem) (arithmeticPool base j).base = modulusWords
  inverse : o.mem.readSize .q ((poolRegion base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  oneValid : (oneRegion base).Valid
  readOne : CanRead (oneRegion base) a
  oneMatches : (readWords (byteView o.mem) (oneRegion base).base).value = 2^384%modulus
  calleeCanonical : ∀ stage ∈ projections ++ generic, canonical (calleeAddress base stage) = true
  doubleCanonical : canonical (base + BitVec.ofInt 64 BlsG2Add.x86DoubleDelta) = true
  doubleReturnCanonical : canonical (base+1260#64) = true
  resumeCanonical : ∀ offset ∈ BlsG2Add.x86Calls, canonical (resume base offset) = true

theorem Access.add {o s : Cpu} {i : Nat} {p q : G2} {auth : Authority} (a : Access o auth)
    (img : AdditionImage (Child.add.receiver o.rip) o auth) (r : Summing o i p q s) :
    ∃ c : BlsG2Add.X86_64.Invocation (Child.add.receiver o.rip), c.cpu = s ∧ Subset c.authority auth := by
  let base := Child.add.receiver o.rip
  let f := layoutAt o
  let first := side i
  have g := a.placed.good
  have dest : (BlsG2Add.X86_64.layout s).destination = f.address (!first) := r.dest
  have output : pointRegion (BlsG2Add.X86_64.layout s).destination = f.buffer (!first) := by
    rw [Stack.buffer_eq,dest];rfl
  have src (b : Bool) : source (BlsG2Add.X86_64.layout s) b = if b then f.low + 288#64 else f.address first := by
    cases b
    · exact r.first
    · exact r.second
  have inputs (b : Bool) : pointRegion (source (BlsG2Add.X86_64.layout s) b) = if b then f.point else f.buffer first := by
    rw [src,Stack.point_eq,Stack.buffer_eq]
    cases b <;> rfl
  have sourceIn (b : Bool) (x) (hit : (pointRegion (source (BlsG2Add.X86_64.layout s) b)).Contains x) :
      f.workspace.Contains x := by
    rw [inputs] at hit
    cases b
    · exact g.buffer_inside first x hit
    · exact g.point_inside x hit
  have resultIn (x) (hit : (pointRegion (BlsG2Add.X86_64.layout s).destination).Contains x) : f.workspace.Contains x :=
    g.buffer_inside (!first) x (by rw [← output];exact hit)
  have child (x) (hit : (stackRegion s).Contains x) : f.callee.Contains x := by
    rw [stackRegion,r.regs.stack] at hit
    exact g.pushStack 1976 (by change 1976+8 ≤ 2464;decide) _ hit
  have link : linkRegion s = childLink o := by rw [linkRegion,r.regs.stack];rfl
  have stable (x) (h : addShared base x) : s.mem.read x = o.mem.read x :=
    a.unchanged r.data.acc.stable x (fun k => img.apart _ k h)
  have cells (x) (h : addShared base x) : (byteView s.mem).cells x = (byteView o.mem).cells x := by
    simp only [byteView,Arm64.Memory.ofFn,stable x h]
  have arith (j) := (words_of_same_cells (arithmeticPool base j) (img.arithmeticValid j)
    (by cases j <;> exact of_decide_eq_true rfl)
    (fun x h => cells x (.inr (.inl ⟨j,h⟩)))).trans (img.arithmeticModulus j)
  have stk x (hit : (stackRegion s).Contains x) := img.apart x (g.child_inside _ (child _ hit))
  have out x (hit : (pointRegion (BlsG2Add.X86_64.layout s).destination).Contains x) := img.apart x (a.inside _ (resultIn _ hit))
  have resources : ∃ c : BlsG2Add.X86_64.Resources base, c.cpu = s ∧ c.authority = auth := by
    refine ⟨{
      cpu := s, authority := auth, pc := r.entry, live := r.live
      code := ?_, codeExtent := img.codeValid s r.entry, executeCode := img.executeCode s r.entry
      sourceValid := ?_, outputValid := by rw [output]; exact g.buffer_valid _
      stackValid := by rw [stackRegion,r.regs.stack];exact a.frameValid (by decide : 1976 ≤ 2456)
      poolValid := img.arithmeticValid .multiply, linkValid := by rw [link];exact a.linkValidChild
      arithmeticValid := img.arithmeticValid
      stackArithmetic := fun j x h => stk x h.1 (.inr (.inl ⟨j,h.2⟩))
      outArithmetic := fun j x h => out x h.1 (.inr (.inl ⟨j,h.2⟩))
      readArithmetic := img.readArithmetic, arithmeticModulus := arith
      stackSource := fun b x h => a.apart x ⟨child _ h.1,sourceIn b _ h.2⟩
      stackOutput := fun x h => a.apart x ⟨child _ h.1,resultIn _ h.2⟩
      stackLink := by rw [link,stackRegion,r.regs.stack];exact a.frameLink (by decide : 1976 ≤ 2456)
      stackPool := fun x h => stk x h.1 (.inr (.inl ⟨.multiply,h.2⟩))
      stackCode := fun j x h => stk x h.1 (.inl ⟨s,r.entry,j,h.2⟩)
      outLink := fun x h => a.apart x ⟨a.linkInside x (link ▸ h.2),resultIn _ h.1⟩
      outPool := fun x h => out x h.1 (.inr (.inl ⟨.multiply,h.2⟩))
      outCode := fun j x h => out x h.1 (.inl ⟨s,r.entry,j,h.2⟩)
      disjoint := ?_
      readSource := fun b x h => a.stackRead x (a.inside _ (sourceIn b _ h))
      readPool := img.readArithmetic .multiply
      readLink := fun x h => a.stackRead x (g.child_inside x (a.linkInside x (link ▸ h)))
      readStack := fun x h => a.stackRead x (g.child_inside x (child _ h))
      writeStack := fun x h => a.stackWrite x (g.child_inside x (child _ h))
      writeOutput := fun x h => a.stackWrite x (a.inside _ (resultIn _ h))
      alignedSource := ?_, alignedOutput := by rw [dest];exact a.buffer _
      alignedStack := by rw [r.regs.stack];exact a.stack.2
      returnCanonical := ?_, calleeCanonical := img.calleeCanonical, doubleCanonical := img.doubleCanonical
      doubleReturnCanonical := img.doubleReturnCanonical, resumeCanonical := img.resumeCanonical
      canonicalInput := ?_, modulusMatches := arith .multiply, inverseMatches := ?_
      oneValid := img.oneValid, readOne := img.readOne
      stackOne := fun x h => stk x h.1 (.inr (.inr h.2))
      outOne := fun x h => out x h.1 (.inr (.inr h.2))
      oneMatches := ?_ },rfl,rfl⟩
    · intro j n fit
      have eq := stable _ (.inl ⟨s,r.entry,j,caller_region_contains_offset _ (img.codeValid s r.entry j) n fit⟩)
      change UInt8.ofBitVec (s.mem.read ((imageRegion s j).base + BitVec.ofNat 64 n)) = _
      rw [eq];exact img.code s r.entry j n fit
    · intro b
      rw [inputs]
      cases b
      · exact g.buffer_valid _
      · exact a.pointValid
    · intro b
      rw [inputs,output]
      cases b
      · exact fun x h => g.opposite first x ⟨h.2,h.1⟩
      · exact fun x h => g.point_buffer (!first) x ⟨h.2,h.1⟩
    · intro b
      rw [src]
      cases b
      · exact a.buffer _
      · have h := a.point
        rw [Stack.point_eq] at h
        exact h
    · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      rw [r.link]
      exact (a.auth.code 394 (by decide +kernel)).1
    · intro b j
      unfold inputValue inputSlot
      rw [src]
      cases b
      · exact r.data.acc.value.canonical j
      · exact r.data.next.canonical j
    · exact (read_word_of_frame (before := o.mem) (after := s.mem) (img.arithmeticValid .multiply)
        (fun x h => cells x (.inr (.inl ⟨.multiply,h⟩))) 48 (by exact of_decide_eq_true rfl)).trans img.inverse
    · rw [words_of_same_cells _ img.oneValid (by change 48 ≤ 48;decide)
        (fun x h => cells x (.inr (.inr h)))]
      exact img.oneMatches
  obtain ⟨c,eq,rights⟩ := resources
  refine ⟨BlsG2Add.X86_64.clip c,eq,?_⟩
  rw [← rights]
  exact ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩

#print axioms Access.add

end Crypto.BlsAggregate.X86_64
