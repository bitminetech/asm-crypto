import Proofs.BlsAggregateKeys.X86AddFrame

namespace Crypto.BlsAggregateKeys.X86_64.Fast

open X86 hiding Image
open Crypto.Baseline
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1AddAffine (projectionStages genericStages x86ADXCalls)
open Crypto.BlsG1AddAffine.X86_64.ADX (Image poolRegion oneRegion linkRegion stackRegion callee resume SamePublic traceBound)
open Crypto.BlsG1AddAffine.X86_64.ADX.Ambient (Call NativeRun paired_native)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 24000
set_option maxHeartbeats 7600000

structure AdditionImage (base : Val) (s : Cpu) : Prop where
  code : ∀ r : Image, loaded r.bytes (r.address base) s
  codeExtent : ∀ r, (BlsG1AddAffine.X86_64.ADX.imageRegion base r).Valid
  poolValid : ∀ op, (poolRegion base op).Valid
  calleeCanonical : ∀ stage ∈ projectionStages ++ genericStages, canonical (callee base stage) = true
  resumeCanonical : ∀ offset ∈ x86ADXCalls, canonical (resume base offset) = true
  doubleCanonical : canonical (Image.double.address base) = true
  doubleResume : canonical (resume base 0x285) = true
  modulusMatches : ∀ op, readWords (byteView s.mem) (poolRegion base op).base = modulusWords
  inverseMatches : s.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {base : Val} {s b : Session true base} {t u : Cpu}
  {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem admit_add (h : Adding s i k p q t) (r : AdditionImage (addBase base) s.cpu) :
    ∃ c : Call (addBase base), c.cpu = t ∧ c.authority = s.rights := by
  have a := h.areas_at
  obtain ⟨_,path⟩ := h.path
  have one : oneRegion (addBase base) = oneLiteral base := one_eq base
  have ov : (oneRegion (addBase base)).Valid := by rw [one,← s.res.pc];exact s.res.placed.pool
  have oneHit x (hit : (oneRegion (addBase base)).Contains x) : otherData true base s.cpu x :=
    .inr (.inl (one ▸ hit))
  have lit op x (hit : (poolRegion (addBase base) op).Contains x) : otherData true base s.cpu x :=
    .inr (.inr (show ∃ i, (poolRegion (addBase base) i).Contains x from ⟨op,hit⟩))
  have exe j x (hit : (BlsG1AddAffine.X86_64.ADX.imageRegion (addBase base) j).Contains x) :
      codeAt true base x := .inl (.inr
        (show ∃ i, (BlsG1AddAffine.X86_64.ADX.imageRegion (addBase base) i).Contains x from ⟨j,hit⟩))
  have pool op x (hit : (poolRegion (addBase base) op).Contains x) :=
    byteView_cells (Session.frozen (s := s) path x (.inr (.inr (.inr (lit op x hit)))))
  have stack x (hit : (stackRegion t).Contains x) := s.res.separated x (.inl (a.stack_area x hit))
  have out x (hit : (BlsG1Double.pointRegion (BlsG1AddAffine.X86_64.ADX.layout t).destination).Contains x) :=
    s.res.separated x (.inl (a.output_area x hit))
  have links := h.links
  have align := h.aligned
  refine ⟨{
    cpu := t, authority := s.rights, pc := h.pc, live := h.live
    code := ?_, codeExtent := r.codeExtent, codeExecutable := ?_
    sourceValid := a.source_valid, outputValid := a.dest_valid, stackValid := a.stack
    poolValid := r.poolValid, oneValid := ov, linkValid := links.1
    stackSource := a.stack_source, stackOutput := a.stack_output, stackLink := links.2.1
    stackPool := fun op x u => stack x u.1 (.inr (.inr (.inr (lit op x u.2))))
    stackOne := fun x u => stack x u.1 (.inr (.inr (.inr (oneHit x u.2))))
    stackCode := fun j x u => stack x u.1 (.inl (exe j x u.2))
    outLink := links.2.2.1
    outPool := fun op x u => out x u.1 (.inr (.inr (.inr (lit op x u.2))))
    outOne := fun x u => out x u.1 (.inr (.inr (.inr (oneHit x u.2))))
    outCode := fun j x u => out x u.1 (.inl (exe j x u.2))
    disjoint := a.apart
    readSource := fun side x u => s.read x (.inl (a.input_area side x u))
    readPool := fun op x u => s.read x (.inr (.inl (lit op x u)))
    readOne := fun x u => s.read x (.inr (.inl (oneHit x u)))
    readLink := fun x u => s.read x (.inl (links.2.2.2 x u))
    readStack := fun x u => s.read x (.inl (a.stack_area x u))
    writeStack := fun x u => s.write x (.inl (a.stack_area x u))
    writeOutput := fun x u => s.write x (.inl (a.output_area x u))
    alignedSource := align.1, alignedOutput := align.2.1, alignedStack := align.2.2
    returnCanonical := ?_, calleeCanonical := r.calleeCanonical, resumeCanonical := r.resumeCanonical
    canonicalInput := h.operands.bounded, oneMatches := ?_
    doubleCanonical := r.doubleCanonical, doubleResume := r.doubleResume
    modulusMatches := ?_, inverseMatches := ?_
    curveFirst := h.operands.curves.1, curveSecond := h.operands.curves.2
  },rfl,rfl⟩
  · intro j n bound
    have hit := caller_region_contains_offset _ (r.codeExtent j) n bound
    change UInt8.ofBitVec (t.mem.read (j.address (addBase base) + BitVec.ofNat 64 n)) = _
    rw [Session.frozen (s := s) path (j.address (addBase base) + BitVec.ofNat 64 n) (.inl (exe j _ hit))]
    exact r.code j n bound
  · intro j n bound
    have hit := exe j _ (caller_region_contains_offset _ (r.codeExtent j) n bound)
    exact ⟨s.res.canonical _ (.inl (.inl hit)),s.res.execute _ hit,hit⟩
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [h.link]
    exact s.addr 257 (by decide +kernel)
  · rw [words_of_same_cells _ ov (by change 48 ≤ 48;decide)
      (fun x v => byteView_cells (Session.frozen (s := s) path x (.inr (.inr (.inr (oneHit x v)))))),one]
    exact s.res.one
  · intro op
    exact (words_of_same_cells _ (r.poolValid op)
      (by cases op <;> exact of_decide_eq_true rfl) (pool op)).trans (r.modulusMatches op)
  · exact (read_word_of_frame (r.poolValid .mul) (pool .mul) 48
      (by exact of_decide_eq_true rfl)).trans r.inverseMatches

theorem add_same {x : Cpu} (l : Adding s i k p q t) (r : Adding b i k p q x)
    (same : Public s.cpu b.cpu) : SamePublic t x := by
  have lo : (layoutAt s.cpu).low = (layoutAt b.cpu).low := congrArg (· - 488#64) same.stack
  have sp := l.stack.trans ((congrArg (· - 496#64) same.stack).trans r.stack.symm)
  exact ⟨l.pc.trans r.pc.symm,sp,l.areas.first.trans (lo.trans r.areas.first.symm),
    (exact_point l.operands.first).trans (exact_point r.operands.first).symm,
    l.operands.second.trans r.operands.second.symm,
    l.areas.second.trans ((congrArg (· + 144#64) lo).trans r.areas.second.symm),
    l.areas.destination.trans ((congrArg (· + 288#64) lo).trans r.areas.destination.symm),
    l.link.trans r.link.symm⟩

theorem finish {c : Call (addBase base)} (h : Adding s i k p q c.cpu)
    (rights : c.authority = s.rights) {e} (z : NativeRun c e u) :
    s.path c.cpu e u ∧ Added s i (G1.add p q) u := by
  have run := z.path
  rw [rights] at run
  have step := embed_add (adx := true) (base := base) run
  obtain ⟨_,before⟩ := h.path
  have r := z.result
  have a := h.areas_at
  have value : BlsG1Double.pointValue (byteView u.mem) (BlsG1AddAffine.X86_64.layout c.cpu).destination =
      BlsG1Double.coordinates (G1.add p q) := r.value.trans h.operands.sum
  rw [h.areas.destination] at value
  refine ⟨step,⟨⟨_,before.append step⟩,?_,r.live,h.memory.trans
    (a.preserved (fun x off => byteView_cells (z.frame x off)))⟩,r.pc.trans h.link,
    ⟨(r.saved 1).trans h.regs.output,(r.saved 2).trans h.regs.key,(r.saved 3).trans h.regs.count⟩,value⟩
  rw [r.stack,h.stack];bv_omega

theorem add_pair {x : Cpu} (same : Public s.cpu b.cpu) (l : Adding s i k p q t) (r : Adding b i k p q x)
    (ls : AdditionImage (addBase base) s.cpu) (lb : AdditionImage (addBase base) b.cpu) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧ e.length ≤ traceBound ∧
      Added s i (G1.add p q) u ∧ Added b i (G1.add p q) y := by
  obtain ⟨c,rfl,cr⟩ := admit_add l ls
  obtain ⟨d,rfl,dr⟩ := admit_add r lb
  obtain ⟨u,y,e,a,b,n⟩ := paired_native c d (add_same l r same)
  obtain ⟨ra,fa⟩ := finish l cr a
  obtain ⟨rb,fb⟩ := finish r dr b
  exact ⟨e,u,y,ra,rb,n,fa,fb⟩

#print axioms add_pair
end Crypto.BlsAggregateKeys.X86_64.Fast
