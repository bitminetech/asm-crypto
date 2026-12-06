import Proofs.KzgChallenge.X86DigestEntry
import Proofs.KzgCellChallenge.X86PreparedWords
import Proofs.KzgCellChallenge.X86CallEdge

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Keccak256 (byteLength)

def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
abbrev nestedStack (s : Cpu) : Region := regionSlice (frame s) 0 512

namespace Digest

open Crypto.Kzg.FrFromDigest.X86_64 (wideStack stack inputRegion outputRegion radixRegion constantsRegion
  multiplyCodeRegion multiplyBase linkageRegion)

structure ABI (args : Inputs) (outer inner : Cpu) : Prop where
  output : inner.regs.get .rdi = outer.regs.get .rdi
  input : inner.regs.get .rsi = (args.digest (outer.regs.get .rdx)).base
  stack : inner.regs.get .rsp = outer.regs.get .rsp - 64#64

abbrev subScope := Crypto.Kzg.FrFromDigest.X86_64.scope

def narrow (base : Val) (s : Cpu) (parent : Authority) : Authority where
  readable p := parent.readable p ∧ (subScope base s).protected p
  writable p := parent.writable p ∧ (subScope base s).exclusive p
  executable p := parent.executable p ∧ (subScope base s).protected p

private theorem wide_stack {args : Inputs} {s t : Cpu} (abi : ABI args s t) :
    wideStack t = regionSlice (frame s) 368 144 := by
  have pos : stack t - 136#64 = s.regs.get .rsp - 568#64 + BitVec.ofNat 64 368 := by
    change t.regs.get .rsp - 136#64 = _
    rw [abi.stack]
    bv_omega
  exact congrArg (fun p : Val => (⟨p,144⟩ : Region)) pos

private theorem output_slice {args : Inputs} {s t : Cpu} (abi : ABI args s t) : outputRegion t = resultRegion s :=
  congrArg (fun p : Val => (⟨p,32⟩ : Region)) abi.output

private theorem input_slice {args : Inputs} {s t : Cpu} (abi : ABI args s t) :
    inputRegion t = args.digest (s.regs.get .rdx) :=
  congrArg (fun p : Val => (⟨p,32⟩ : Region)) abi.input

abbrev Loaded := Crypto.Kzg.Challenge.X86_64.Digest.Loaded
abbrev ChildInvocation := Crypto.Kzg.Challenge.X86_64.Digest.ChildInvocation

set_option maxHeartbeats 5000000 in
def invocation {image : Image} {base : Val} (c : Invocation image base) (s : Cpu) (abi : ABI c.args c.cpu s)
    (pc : s.rip = callTarget image base false) (live : s.ms = none)
    (loaded : Loaded (callTarget image base false) s)
    (returnAddress : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (radixAlign : (radixRegion (callTarget image base false)).base.toNat % 8 = 0)
    (constantsAlign : (constantsRegion (callTarget image base false)).base.toNat % 8 = 0) :
    ChildInvocation (callTarget image base false) := by
  let d := callTarget image base false
  let w := c.args.work (c.cpu.regs.get .rdx)
  let stackAll := frame c.cpu
  let result := resultRegion c.cpu
  let text := Crypto.Kzg.FrFromDigest.X86_64.codeRegion d
  let mul := multiplyCodeRegion d
  let radix := radixRegion d
  let pool := constantsRegion d
  have wf : w ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [w, exclusive]
  have sf : stackAll ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [stackAll, exclusive]
  have rf : result ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by simp [result, resultRegion, exclusive]
  have xf : text ∈ shared c.request (codeRegions image base c.cpu) := by simp [text, d, shared, codeRegions, executableRegions, callTarget]
  have mf : mul ∈ shared c.request (codeRegions image base c.cpu) := by simp [mul, d, shared, codeRegions, executableRegions, callTarget]
  have pf : radix ∈ shared c.request (codeRegions image base c.cpu) := by simp [radix, d, shared, codeRegions, executableRegions, callTarget]
  have cf : pool ∈ shared c.request (codeRegions image base c.cpu) := by simp [pool, d, shared, codeRegions, executableRegions, callTarget]
  have wv := c.geometry.valid _ (List.mem_append_right _ wf)
  have sv := c.geometry.valid _ (List.mem_append_right _ sf)
  have wideValid : (wideStack s).Valid := by
    rw [wide_stack abi]
    exact regionSlice_valid _ _ _ sv (by change _ ≤ 568; decide)
  have wideSub : ∀ p, (wideStack s).Contains p → stackAll.Contains p := by
    intro p h
    rw [wide_stack abi] at h
    exact regionSlice_inside _ _ _ sv (by change _ ≤ 568; decide) p h
  have inputValid : (inputRegion s).Valid := by
    rw [input_slice abi]
    exact digest_valid wv
  have inputSub : ∀ p, (inputRegion s).Contains p → w.Contains p := by
    intro p h
    rw [input_slice abi] at h
    exact digest_inside wv p h
  have outputSub : ∀ p, (outputRegion s).Contains p → result.Contains p := by
    intro p h; rw [output_slice abi] at h; exact h
  have ownedSub : ∀ p, (Crypto.Kzg.FrFromDigest.X86_64.ownedStack s).Contains p → (wideStack s).Contains p := by
    intro p h
    change (stack s - 136#64).toNat ≤ p.toNat ∧ p.toNat < (stack s - 136#64).toNat + 136 at h
    change (stack s - 136#64).toNat ≤ p.toNat ∧ p.toNat < (stack s - 136#64).toNat + 144
    exact ⟨h.1, by have := h.2; omega⟩
  have childStack : ∀ p, (wideStack s).Contains p → (subScope d s).protected p := by
    intro p within
    by_cases privateSlot : (Crypto.Kzg.FrFromDigest.X86_64.ownedStack s).Contains p
    · exact .inr (.inl privateSlot)
    · have relation : linkageRegion s = regionSlice (wideStack s) 136 8 := by
        have off : stack s - 136#64 + BitVec.ofNat 64 136 = stack s := BitVec.sub_add_cancel _ _
        exact congrArg (fun p => (⟨p, 8⟩ : Region)) off.symm
      apply Or.inl
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      rw [relation]
      have starts : (wideStack s).base.toNat + 136 < 2 ^ 64 := by
        have h := wideValid
        change (wideStack s).base.toNat + 144 ≤ 2 ^ 64 at h
        omega
      have actual : (regionSlice (wideStack s) 136 8).base.toNat = (wideStack s).base.toNat + 136 := by
        change ((wideStack s).base + BitVec.ofNat 64 136).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64), Nat.mod_eq_of_lt starts]
      change (regionSlice (wideStack s) 136 8).base.toNat ≤ p.toNat ∧
        p.toNat < (regionSlice (wideStack s) 136 8).base.toNat + 8
      change (wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 144 at within
      change ¬((wideStack s).base.toNat ≤ p.toNat ∧ p.toNat < (wideStack s).base.toNat + 136) at privateSlot
      rw [actual]
      omega
  have access (p : Val) (h : c.scope.protected p) (k : (subScope d s).protected p) :
      canonical p = true ∧ (narrow d s c.authority).readable p :=
    ⟨c.canonicalData p h, c.readable p h, k⟩
  have executable (r : Region) (h : r ∈ shared c.request (codeRegions image base c.cpu))
      (x : r ∈ [codeRegion image base, hashRegion image base, text, mul])
      (p : Val) (hit : r.Contains p) (k : (subScope d s).protected p) :
      canonical p = true ∧ (narrow d s c.authority).executable p :=
    ⟨c.canonicalData _ (.inl ⟨_, h, hit⟩), c.executable _ x _ hit, k⟩
  refine
    { cpu := s
      authority := narrow d s c.authority
      pc := pc
      live := live
      code := loaded.code
      multiplyImage := loaded.multiply
      stackAlign := ?_
      radixAlign := radixAlign
      outputAlign := ?_
      constantsAlign := constantsAlign
      stackValid := wideValid
      codeValid := c.geometry.valid _ (List.mem_append_left _ xf)
      calleeValid := c.geometry.valid _ (List.mem_append_left _ mf)
      inputValid := inputValid
      radixValid := c.geometry.valid _ (List.mem_append_left _ pf)
      outputValid := by rw [output_slice abi]; exact c.geometry.valid _ (List.mem_append_right _ rf)
      constantsValid := c.geometry.valid _ (List.mem_append_left _ cf)
      stackInput := fun p h => c.geometry.workStack p ⟨inputSub p h.2, wideSub p h.1⟩
      outputInput := fun p h => c.geometry.resultWork p ⟨outputSub p h.1, inputSub p h.2⟩
      stackRadix := fun p h => c.geometry.readWrite _ sf _ pf p ⟨wideSub p h.1, h.2⟩
      stackOutput := fun p h => c.geometry.resultStack p ⟨outputSub p h.2, wideSub p h.1⟩
      stackConstants := fun p h => c.geometry.readWrite _ sf _ cf p ⟨wideSub p h.1, h.2⟩
      stackCode := fun p h => c.geometry.readWrite _ sf _ xf p ⟨wideSub p h.1, h.2⟩
      stackCallee := fun p h => c.geometry.readWrite _ sf _ mf p ⟨wideSub p h.1, h.2⟩
      outputCode := fun p h => c.geometry.readWrite _ rf _ xf p ⟨outputSub p h.1, h.2⟩
      outputCallee := fun p h => c.geometry.readWrite _ rf _ mf p ⟨outputSub p h.1, h.2⟩
      outputConstants := fun p h => c.geometry.readWrite _ rf _ cf p ⟨outputSub p h.1, h.2⟩
      codeRights := fun p h => executable text xf (by simp) p h (.inl (.inl h))
      calleeRights := fun p h => executable mul mf (by simp) p h (.inl (.inr (.inl h)))
      codeReadOnly := fun p x w => c.executableReadonly p x.1 w.1
      outputRadix := fun p h => c.geometry.readWrite _ rf _ pf p ⟨outputSub p h.1, h.2⟩
      readInput := fun p h => access p (.inr ⟨_, wf, inputSub p h⟩) (.inl (.inr (.inr (.inr (.inr (.inr h))))))
      readRadix := fun p h => access p (.inl ⟨_, pf, h⟩) (.inl (.inr (.inr (.inr (.inr (.inl h))))))
      readConstants := fun p h => access p (.inl ⟨_, cf, h⟩) (.inl (.inr (.inr (.inl h))))
      readStack := fun p h => access p (.inr ⟨_, sf, wideSub p h⟩) (childStack p h)
      writeStack := fun p h => ⟨c.canonicalData _ (.inr ⟨_, sf, wideSub p (ownedSub p h)⟩),
        c.writable _ ⟨_, sf, wideSub p (ownedSub p h)⟩, .inl h⟩
      writeOutput := fun p h => ⟨c.canonicalData _ (.inr ⟨_, rf, outputSub p h⟩),
        c.writable _ ⟨_, rf, outputSub p h⟩, .inr h⟩
      returnCanonical := returnAddress
      radixImage := loaded.radix
      modulusImage := loaded.modulus
      inverseImage := loaded.inverse
      permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩ }
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [abi.stack, BitVec.toNat_sub]
    change ((2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8
    have := c.stackAligned
    have := (c.cpu.regs.get .rsp).isLt
    omega
  · rw [output_slice abi]
    exact c.geometry.aligned _ (List.mem_append_right _ rf)

end Digest
end Crypto.Kzg.CellChallenge.X86_64
