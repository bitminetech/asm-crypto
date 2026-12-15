import Proofs.BlsSkToPk.X86SecretReplay

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsSecretKey.X86_64 (Invocation scope codeRegion tableRegion poolWords keyRegion
  resultRegion linkRegion poolAddress)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrSub (modulusWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def linkSlot (s : Cpu) := (layoutAt s).part 1880 8

theorem link_eq (s : Cpu) : linkSlot s = ⟨(layoutAt s).low - 8#64,8⟩ := by
  unfold linkSlot Stack.part Stack.area Stack.bytes Stack.low Crypto.HMACSHA256.stackRegion
    Crypto.HMACSHA256.regionSlice layoutAt
  congr 1
  bv_omega

structure ParserResources (base : Val) (a : Authority) (s : Cpu) : Prop where
  loaded : Crypto.X86_64.FieldReplay.loaded BlsSecretKey.X86_64.instructions (secretBase base) s
  code : (codeRegion (secretBase base)).Valid
  table : (tableRegion (secretBase base)).Valid
  valid : (input s).Valid
  space : (layoutAt s).Good
  align : (s.regs.get .rsp).toNat % 16 = 8
  separate : (layoutAt s).area.Disjoint (codeRegion (secretBase base))
  inputAway : (input s).Disjoint (layoutAt s).area
  tableAway : (tableRegion (secretBase base)).Disjoint (layoutAt s).area
  returnOK : canonical (Child.secret.link base) = true
  executable : ∀ p, (codeRegion (secretBase base)).Contains p → canonical p = true ∧ a.executable p
  constants : ∀ p, (tableRegion (secretBase base)).Contains p → canonical p = true ∧ a.readable p
  readable : ∀ p, (input s).Contains p → canonical p = true ∧ a.readable p
  stackRead : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.readable p
  stackWrite : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p
  readOnly : ∀ p, a.executable p → ¬a.writable p
  literal : poolWords s (secretBase base) = modulusWords

variable {base : Val} {a : Authority} {s t : Cpu}

theorem Launched.return_eq (h : Launched base s t) :
    t.mem.readSize .q (t.regs.get .rsp) = Child.secret.link base := by
  rw [h.memory,h.stack,readSize_writeSize_q]

theorem Launched.modulus_eq (r : ParserResources base a s) (h : Launched base s t) :
    poolWords t (secretBase base) = modulusWords := by
  have same (p : Val) (hit : (tableRegion (secretBase base)).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    have eq : t.mem.read p = s.mem.read p := h.outside r.space p
      (fun stk => r.tableAway p ⟨hit,stk⟩)
    simp only [byteView,Arm64.Memory.ofFn,eq]
  have eq := Crypto.P256.PointLoad.read_limbs_on r.table same 0 (by change 0 + 32 ≤ 32; decide)
  simp only [tableRegion,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at eq
  rw [← r.literal]
  simp only [poolWords,byteView_read64]
  exact eq

def parserAuthority (base : Val) (a : Authority) (t : Cpu) : Authority :=
  ⟨fun p => a.readable p ∧ (scope (secretBase base) t).protected p,
   fun p => a.writable p ∧ (resultRegion t).Contains p,
   fun p => a.executable p ∧ (codeRegion (secretBase base)).Contains p⟩

def parserCall (r : ParserResources base a s) (h : Launched base s t)
    (run : Both base a s (launchTrace s) t) : Invocation (secretBase base) := by
  have inputEq : keyRegion t = input s := by rw [keyRegion,h.input]; rfl
  have outputEq : resultRegion t = (layoutAt s).scalar := by rw [resultRegion,h.scalar,Stack.scalar_eq]
  have linkEq : linkRegion t = linkSlot s := by rw [linkRegion,h.stack,link_eq]
  have f : 1888 + 32 ≤ (layoutAt s).bytes := by change 1888 + 32 ≤ 2264; decide
  have g : 1880 + 8 ≤ (layoutAt s).bytes := by change 1880 + 8 ≤ 2264; decide
  have sub : ∀ p, (resultRegion t).Contains p → (layoutAt s).area.Contains p := by
    rw [outputEq]; exact r.space.inside _ _ f
  refine {
    cpu := t, authority := parserAuthority base a t, entry := h.pc,live := h.live
    image := (run.standard s).keeps_code ⟨?_,r.readOnly⟩ r.loaded
    codeExtent := r.code, inputExtent := by rw [inputEq]; exact r.valid
    outputExtent := by rw [outputEq]; exact r.space.extent _ _ f
    tableExtent := r.table,returnExtent := by rw [linkEq]; exact r.space.extent _ _ g
    stackAligned := ?_
    outputCode := fun p hit => r.separate p ⟨sub p hit.1,hit.2⟩
    outputKey := fun p hit => r.inputAway p ⟨inputEq ▸ hit.2,sub p hit.1⟩
    outputTable := fun p hit => r.tableAway p ⟨hit.2,sub p hit.1⟩
    outputLink := ?_
    executable := fun p hit => ⟨(r.executable p hit).1,(r.executable p hit).2,hit⟩
    input := ?_
    constants := fun p hit => ⟨(r.constants p hit).1,(r.constants p hit).2,.inl (.inr (.inr (.inl hit)))⟩
    writable := fun p hit => ⟨(r.stackWrite p (sub p hit)).1,(r.stackWrite p (sub p hit)).2,hit⟩
    returnRead := ?_
    returnCanonical := by change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true; rw [h.return_eq]; exact r.returnOK
    readOnlyImage := fun p x w => r.readOnly p x.1 w.1
    modulus := h.modulus_eq r
    permissions := ⟨fun _ x => x.2,fun _ x => x.2,fun _ x => .inl (.inl x.2)⟩ }
  · intro j hj
    exact r.executable _ (Crypto.ARM64.Imported.caller_region_contains_offset _ r.code _ hj)
  · rw [linkEq,link_eq]
    change (s.regs.get .rsp - 376#64 - 8#64).toNat % 16 = 8
    have bound : 2264 ≤ (s.regs.get .rsp).toNat := r.space.room
    have align := r.align
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 384#64 ≤ _; bv_omega)]
    change ((s.regs.get .rsp).toNat - 384) % 16 = 8
    omega
  · rw [linkEq,outputEq]
    exact fun p hit => r.space.separate 1880 8 1888 32 (by decide) f p ⟨hit.2,hit.1⟩
  · intro p hit
    have grant := r.readable p (inputEq ▸ hit)
    exact ⟨grant.1,grant.2,.inl (.inr (.inl hit))⟩
  · intro p hit
    have grant := r.stackRead p (r.space.inside _ _ g p (show (linkSlot s).Contains p from linkEq ▸ hit))
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inr hit)))⟩

end Crypto.BlsSkToPk.X86_64
