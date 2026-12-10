import Proofs.BlsG1Uncompress.X86CallerMultiplySetup

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

structure ProductResult (base : Val) (site : CallerProduct) (start entry out : Cpu) : Prop where
  pc : out.rip = base + BitVec.ofNat 64 site.resume
  stack : out.regs.get .rsp = start.regs.get .rsp
  live : out.ms = none
  rbp : out.regs.get .rbp = entry.regs.get .rbp
  r12 : out.regs.get .r12 = entry.regs.get .r12
  value : (readLimbs out.mem (entry.regs.get .rdx)).value =
    Crypto.BlsFpMul.referenceValue (readLimbs entry.mem (entry.regs.get .rdi)).value
      (readLimbs entry.mem (entry.regs.get .rsi)).value
  frame : ∀ p, ¬(Region.mk (entry.regs.get .rsp - 56#64) 56).Contains p →
    ¬(Region.mk (entry.regs.get .rdx) 48).Contains p → out.mem.read p = entry.mem.read p

theorem product_output (out : Cpu) (answer : Words) (m : Arm64.Memory) (p : Val)
    (written : byteView out.mem = writeWords m p (nthWord answer) 6) :
    readLimbs out.mem p = answer := by
  rw [native_limbs, written]
  have one (i : Fin 6) : (writeWords m p (nthWord answer) 6).read64
      (p + BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have h3 := one 3
  have h4 := one 4
  have h5 := one 5
  cases answer
  simp [readWords, nthWord] at h0 h1 h2 h3 h4 h5 ⊢
  exact ⟨h0, h1, h2, h3, h4, h5⟩

section
open Crypto.BlsFpMul.X86_64.StandardCall hiding readLimbs

theorem caller_standard_product_paired {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} (site : CallerProduct)
    (left : CallerResources false base rightsA a) (right : CallerResources false base rightsB b)
    (pathA : LinkedReplay (completeFamily false base) (callerAuthority false base a rightsA) a events (site.entry false s))
    (pathB : LinkedReplay (completeFamily false base) (callerAuthority false base b rightsB) b events (site.entry false t))
    (spA : s.regs.get .rsp = a.regs.get .rsp - 264#64) (spB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (edgeA : MultiplyEntered s (site.entry false s) (CallerProduct.target false base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (edgeB : MultiplyEntered t (site.entry false t) (CallerProduct.target false base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (boundA : (readLimbs (site.entry false s).mem ((site.entry false s).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus)
    (boundB : (readLimbs (site.entry false t).mem ((site.entry false t).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus) :
    ∃ x y tail,
      LinkedReplay (completeFamily false base) (callerAuthority false base a rightsA) a tail x ∧
      LinkedReplay (completeFamily false base) (callerAuthority false base b rightsB) b tail y ∧
      ProductResult base site s (site.entry false s) x ∧ ProductResult base site t (site.entry false t) y ∧ tail.length ≤ events.length + 10000 := by
  let ea := site.entry false s
  let eb := site.entry false t
  let ca := callerStandardMultiply left site spA edgeA pathA boundA
  let cb := callerStandardMultiply right site spB edgeB pathB boundB
  have same : PublicPointers ca.cpu cb.cpu := by
    change PublicPointers ea eb
    exact ⟨edgeA.stack.trans ((congrArg (fun v => v - 8#64) sameStack).trans edgeB.stack.symm),
      edgeA.output.trans ((congrArg (fun v => v + BitVec.ofNat 64 site.out) sameStack).trans edgeB.output.symm),
      edgeA.operandA.trans ((congrArg (fun v => v + BitVec.ofNat 64 site.left) sameStack).trans edgeB.operandA.symm),
      edgeA.operandB.trans ((congrArg (fun v => v + 0#64) sameStack).trans edgeB.operandB.symm)⟩
  obtain ⟨tail, runA, runB, ansA, ansB, resA, resB, count⟩ :=
    paired_standard_multiply (base := base) ca cb same
  have result {before entry : Cpu} (c : Invocation (CallerProduct.target false base))
      (cpu : c.cpu = entry)
      (edge : MultiplyEntered before entry (CallerProduct.target false base)
        (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
      (ans : Words)
      (run : LinkedReplay (standardParserFamily base) c.authority c.cpu tail (execute stagedCode c.cpu))
      (res : NativeResult c.cpu (execute stagedCode c.cpu) ans) :
      ProductResult base site before entry (execute stagedCode c.cpu) := by
    have keep (addr : Val) (scratch : ¬(scratchRegion c.cpu).Contains addr)
        (output : ¬(resultRegion c.cpu).Contains addr) :
        (execute stagedCode c.cpu).mem.read addr = c.cpu.mem.read addr :=
      run.keeps_unwritable _ (fun h => (c.permissions.write _ h).elim output scratch)
    have output := product_output _ ans _ _ res.memory
    have value := res.value
    change ans.value = Crypto.BlsFpMul.referenceValue
      (Crypto.Kzg.FrMul.pack (wordsAt (afterSave c.cpu).mem (leftRegion c.cpu).base))
      (Crypto.Kzg.FrMul.pack (wordsAt (afterSave c.cpu).mem (rightRegion c.cpu).base)) at value
    rw [c.leftWord, c.rightWord, pack_words, pack_words] at value
    change ans.value = Crypto.BlsFpMul.referenceValue
      (readLimbs c.cpu.mem (c.cpu.regs.get .rdi)).value (readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value at value
    refine ⟨?_, ?_, res.live, ?_, ?_, ?_, ?_⟩
    · rw [res.returns, cpu, edge.memory, edge.stack, Crypto.X86_64.read64_write64]
    · rw [res.stack, cpu, edge.stack]
      bv_omega
    · simpa only [cpu] using res.rbp
    · simpa only [cpu] using res.r12
    · rw [← cpu, output]
      exact value
    · intro addr scratch output
      rw [← cpu] at scratch output ⊢
      exact keep addr scratch output
  have outerA := standard_parser_replay_outer (scope := callScope (CallerProduct.target false base) ea)
    (code := (codeRegion (CallerProduct.target false base)).Contains) runA
  have outerB := standard_parser_replay_outer (scope := callScope (CallerProduct.target false base) eb)
    (code := (codeRegion (CallerProduct.target false base)).Contains) runB
  exact ⟨_, _, _, pathA.append (((outerA.sumRight _).sumRight _).sumLeft _),
    pathB.append (((outerB.sumRight _).sumRight _).sumLeft _),
    result ca rfl edgeA ansA runA resA, result cb rfl edgeB ansB runB resB, by simp only [List.length_append]; omega⟩

end

section
open Crypto.BlsFpMul.X86_64.ADX hiding readLimbs

theorem caller_adx_product_paired {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} (site : CallerProduct)
    (left : CallerResources true base rightsA a) (right : CallerResources true base rightsB b)
    (pathA : LinkedReplay (completeFamily true base) (callerAuthority true base a rightsA) a events (site.entry true s))
    (pathB : LinkedReplay (completeFamily true base) (callerAuthority true base b rightsB) b events (site.entry true t))
    (spA : s.regs.get .rsp = a.regs.get .rsp - 264#64) (spB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (edgeA : MultiplyEntered s (site.entry true s) (CallerProduct.target true base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (edgeB : MultiplyEntered t (site.entry true t) (CallerProduct.target true base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (boundA : (readLimbs (site.entry true s).mem ((site.entry true s).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus)
    (boundB : (readLimbs (site.entry true t).mem ((site.entry true t).regs.get .rsi)).value < Crypto.BlsFpNeg.modulus) :
    ∃ x y tail,
      LinkedReplay (completeFamily true base) (callerAuthority true base a rightsA) a tail x ∧
      LinkedReplay (completeFamily true base) (callerAuthority true base b rightsB) b tail y ∧
      ProductResult base site s (site.entry true s) x ∧ ProductResult base site t (site.entry true t) y ∧ tail.length ≤ events.length + 10000 := by
  let ea := site.entry true s
  let eb := site.entry true t
  let ca := callerADXMultiply left site spA edgeA pathA boundA
  let cb := callerADXMultiply right site spB edgeB pathB boundB
  have same : PublicPointers ca.cpu cb.cpu := by
    change PublicPointers ea eb
    exact ⟨edgeA.stack.trans ((congrArg (fun v => v - 8#64) sameStack).trans edgeB.stack.symm),
      edgeA.output.trans ((congrArg (fun v => v + BitVec.ofNat 64 site.out) sameStack).trans edgeB.output.symm),
      edgeA.operandA.trans ((congrArg (fun v => v + BitVec.ofNat 64 site.left) sameStack).trans edgeB.operandA.symm),
      edgeA.operandB.trans ((congrArg (fun v => v + 0#64) sameStack).trans edgeB.operandB.symm)⟩
  obtain ⟨tail, runA, runB, ansA, ansB, resA, resB, count⟩ :=
    paired_adx_multiply (base := base) ca cb same
  have result {before entry : Cpu} (c : Invocation (CallerProduct.target true base))
      (cpu : c.cpu = entry)
      (edge : MultiplyEntered before entry (CallerProduct.target true base)
        (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
      (ans : Words)
      (run : LinkedReplay (adxParserFamily base) c.authority c.cpu tail (execute stagedCode c.cpu))
      (res : NativeResult c.cpu (execute stagedCode c.cpu) ans) :
      ProductResult base site before entry (execute stagedCode c.cpu) := by
    have keep (addr : Val) (scratch : ¬(scratchRegion c.cpu).Contains addr)
        (output : ¬(resultRegion c.cpu).Contains addr) :
        (execute stagedCode c.cpu).mem.read addr = c.cpu.mem.read addr :=
      run.keeps_unwritable _ (fun h => (c.permissions.write _ h).elim output scratch)
    have output := product_output _ ans _ _ res.memory
    have value := res.value
    change ans.value = Crypto.BlsFpMul.referenceValue
      (Crypto.Kzg.FrMul.pack (wordsAt (afterSave c.cpu).mem (leftRegion c.cpu).base))
      (Crypto.Kzg.FrMul.pack (wordsAt (afterSave c.cpu).mem (rightRegion c.cpu).base)) at value
    rw [c.leftWord, c.rightWord, pack_words, pack_words] at value
    change ans.value = Crypto.BlsFpMul.referenceValue
      (readLimbs c.cpu.mem (c.cpu.regs.get .rdi)).value (readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value at value
    refine ⟨?_, ?_, res.live, ?_, ?_, ?_, ?_⟩
    · rw [res.returns, cpu, edge.memory, edge.stack, Crypto.X86_64.read64_write64]
    · rw [res.stack, cpu, edge.stack]
      bv_omega
    · simpa only [cpu] using res.rbp
    · simpa only [cpu] using res.r12
    · rw [← cpu, output]
      exact value
    · intro addr scratch output
      rw [← cpu] at scratch output ⊢
      exact keep addr scratch output
  have outerA := parser_replay_outer (scope := callScope (CallerProduct.target true base) ea)
    (code := (codeRegion (CallerProduct.target true base)).Contains) runA
  have outerB := parser_replay_outer (scope := callScope (CallerProduct.target true base) eb)
    (code := (codeRegion (CallerProduct.target true base)).Contains) runB
  exact ⟨_, _, _, pathA.append (((outerA.sumRight _).sumRight _).sumLeft _),
    pathB.append (((outerB.sumRight _).sumRight _).sumLeft _),
    result ca rfl edgeA ansA runA resA, result cb rfl edgeB ansB runB resB, by simp only [List.length_append]; omega⟩

end

end Crypto.BlsG1Uncompress.X86_64

