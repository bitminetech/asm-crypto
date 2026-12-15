import Proofs.BlsSkToPk.X86MulLaunch

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned pointInput pointOutput scalarInput entryLink)
set_option maxRecDepth 17000
set_option maxHeartbeats 4400000

variable {base : Val} {s t : Cpu}

theorem AtMul.workspace (h : AtMul base s t) (good : (layoutAt s).Good) :
    ∃ u, Staging base s u ∧
      ∀ p, (layoutAt s).workspace.Contains p → (byteView t.mem).cells p = (byteView u.mem).cells p := by
  obtain ⟨u,b,m⟩ := h.before
  refine ⟨u,b,?_⟩
  intro p hit
  have fit : 1888+320 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have valid : (linkSlot s).Valid := good.extent 1880 8 (by change _ ≤ 2264;decide)
  have d := caller_outside_delta _ valid p (fun x => good.separate 1880 8 _ _ (by decide) fit p ⟨x,hit⟩)
  rw [link_eq] at d
  rw [m,byteView_write64]
  exact write64_cells_outside _ _ _ _ d

theorem AtMul.areas (h : AtMul base s t) :
    callerOwned t = (layoutAt s).part 0 1880 ∧ entryLink t = linkSlot s ∧
    pointInput t = (layoutAt s).source ∧ scalarInput t = (layoutAt s).scalar ∧
    pointOutput t = (layoutAt s).result := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [callerOwned,h.stack]
    unfold Stack.low Stack.part Stack.area Stack.bytes Crypto.HMACSHA256.stackRegion
      Crypto.HMACSHA256.regionSlice layoutAt
    congr 1
    bv_omega
  · rw [entryLink,h.stack,link_eq]
  · rw [pointInput,pointRegion,h.point,Stack.source_eq]
  · rw [scalarInput,h.scalar,Stack.scalar_eq]
  · rw [pointOutput,pointRegion,h.result,Stack.result_eq]

theorem AtMul.values (h : AtMul base s t) (good : (layoutAt s).Good) :
    pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates generator ∧
    (readLimbs (byteView t.mem) (t.regs.get .rsi)).value = Crypto.BlsSecretKey.keyValue (key s) := by
  obtain ⟨u,b,same⟩ := h.workspace good
  have fit : 1888+320 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have pval : (layoutAt s).source.Valid := good.extent 1920 144 (by change _ ≤ 2264;decide)
  have kval : (layoutAt s).scalar.Valid := good.extent 1888 32 (by change _ ≤ 2264;decide)
  have point (p : Val) (hit : (layoutAt s).source.Contains p) :=
    same p (good.subset 1920 144 _ _ (by decide) (by decide) fit p hit)
  have scalar (p : Val) (hit : (layoutAt s).scalar.Contains p) :=
    same p (good.subset 1888 32 _ _ (by decide) (by decide) fit p hit)
  rw [h.point,h.scalar]
  rw [Stack.source_eq] at pval point
  have left := Crypto.BlsG1Add.Standard.X86_64.point_agrees _ _ _ pval point
  have right := Crypto.P256.PointLoad.read_limbs_on kval scalar 0 (by change _ ≤ 32;decide)
  simp only [Stack.scalar_eq,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at right
  rw [left,right]
  exact ⟨b.memory.point,b.memory.scalar⟩

end Crypto.BlsSkToPk.X86_64
