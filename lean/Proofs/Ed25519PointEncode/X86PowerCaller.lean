import Proofs.Ed25519PointEncode.X86PowerInput

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

local notation "Pow" => Crypto.Ed25519.FePow.X86_64.Caller
local notation "childStack" => Crypto.Ed25519.FePow.X86_64.stackArea
local notation "childInput" => Crypto.Ed25519.FePow.X86_64.inputArea
local notation "childReturn" => Crypto.Ed25519.FePow.X86_64.returnArea
local notation "childOutput" => Crypto.Ed25519.FePow.X86_64.outputArea
local notation "childExponent" => Crypto.Ed25519.FePow.X86_64.exponentArea
local notation "childCode" => Crypto.Ed25519.FePow.X86_64.wrapperArea
local notation "childMul" => Crypto.Ed25519.FePow.X86_64.multiplierArea

structure PowerAlignment {base : Val} (c : Invocation base) : Prop where
  input : (inputRegion c.cpu).base.toNat % 8 = 0
  exponent : (exponentRegion base).base.toNat % 8 = 0
  stack : (c.cpu.regs.get .rsp).toNat % 16 = 8

private theorem powerStackFits {base : Val} (c : Invocation base) :
    232 ≤ ((powerEntry c.cpu).regs.get .rsp).toNat := by
  rw [powerEntry_sp c, BitVec.toNat_sub_of_le (show 160#64 ≤ c.cpu.regs.get .rsp from by
    have := c.stackFits
    change 160 ≤ (c.cpu.regs.get .rsp).toNat
    omega)]
  have := c.stackFits
  change 232 ≤ (c.cpu.regs.get .rsp).toNat - 160
  omega

private theorem powerStackAligned {base : Val} (c : Invocation base) (a : PowerAlignment c) :
    ((powerEntry c.cpu).regs.get .rsp).toNat % 16 = 8 := by
  rw [powerEntry_sp c, BitVec.toNat_sub_of_le (show 160#64 ≤ c.cpu.regs.get .rsp from by
    have := c.stackFits
    change 160 ≤ (c.cpu.regs.get .rsp).toNat
    omega)]
  have := c.stackFits
  have aligned := a.stack
  change ((c.cpu.regs.get .rsp).toNat - 160) % 16 = 8
  omega

private theorem powerOutputAligned {base : Val} (c : Invocation base) (a : PowerAlignment c) :
    (childOutput (powerEntry c.cpu)).base.toNat % 8 = 0 := by
  change ((powerEntry c.cpu).regs.get .rdx).toNat % 8 = 0
  rw [powerEntry_output c, BitVec.toNat_sub_of_le (show 152#64 ≤ c.cpu.regs.get .rsp from by
    have := c.stackFits
    change 152 ≤ (c.cpu.regs.get .rsp).toNat
    omega)]
  have aligned := a.stack
  change ((c.cpu.regs.get .rsp).toNat - 152) % 8 = 0
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def powerCaller {base : Val} (c : Invocation base) (aligned : PowerAlignment c) :
    Pow (powerBase base) := by
  let u := powerEntry c.cpu
  have inside (p : Val) := powerAreasContained c p
  have childRead (p : Val) :
      (childCode (powerBase base)).Contains p ∨ (childMul (powerBase base)).Contains p ∨
        (childInput u).Contains p ∨ (childExponent u).Contains p → readFootprint base c.cpu p := by
    rintro (wrapper | mul | input | exponent)
    · exact .inr (.inl wrapper)
    · exact .inr (.inr (.inl mul))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ((inside p).2.2.2 input))))))
    · rw [show u = powerEntry c.cpu from rfl, powerExponentIdentity c] at exponent
      exact .inr (.inr (.inr (.inr (.inl exponent))))
  have disjoint {r t : Region} (inStack : ∀ p, r.Contains p → (stackRegion c.cpu).Contains p)
      (inRead : ∀ p, t.Contains p → readFootprint base c.cpu p) : r.Disjoint t :=
    fun p hit => c.stackShared p (inStack p hit.1) (inRead p hit.2)
  have stack p : (childStack u).Contains p → (stackRegion c.cpu).Contains p := (inside p).1
  have output p : (childOutput u).Contains p → (stackRegion c.cpu).Contains p := (inside p).2.2.1
  have wrapper p h := childRead p (.inl h)
  have mul p h := childRead p (.inr (.inl h))
  have input p h := childRead p (.inr (.inr (.inl h)))
  have exponent p h := childRead p (.inr (.inr (.inr h)))
  have mulAddress : (childMul (powerBase base)).base = multiplyBase base := by
    simp only [Crypto.Ed25519.FePow.X86_64.multiplierArea, powerBase, multiplyBase, BitVec.add_assoc]
    rfl
  have fits := powerAreaFits c
  have apart := powerWritableDisjoint c
  have childAddresses :
      ∀ p, (Crypto.Ed25519.FePow.X86_64.borrowScope (powerBase base) u).protected p → canonical p = true := by
    intro p h
    apply c.addresses
    rcases h with (w | m | ret | inp | exp) | (stk | out)
    · exact .inl (wrapper p w)
    · exact .inl (mul p m)
    · exact .inr (.inl ((inside p).2.1 ret))
    · exact .inl (input p inp)
    · exact .inl (exponent p exp)
    · exact .inr (.inl (stack p stk))
    · exact .inr (.inl (output p out))
  refine {
    cpu := u
    auth := c.auth
    entry := (powerDirectPath c).pc.trans (powerCallTarget c)
    live := (powerDirectPath c).live
    wrapper := powerEntry_keepsText c c.powerCode c.power
    wrapperExec := ?_
    multiplier := mulAddress.symm ▸ powerEntry_keepsText c c.multiplierCode c.multiplier
    multiplierExec := ?_
    wrapperValid := c.powerFits
    multiplierValid := c.multiplierFits
    inputValid := fits.2.2.2.1
    exponentValid := fits.2.2.2.2
    outputValid := fits.2.2.1
    returnValid := fits.2.1
    inputAligned := ?_
    exponentAligned := congrArg (fun (r : Region) => r.base.toNat % 8) (powerExponentIdentity c) |>.trans aligned.exponent
    outputAligned := powerOutputAligned c aligned
    stackAligned := powerStackAligned c aligned
    stackFits := powerStackFits c
    returnPC := powerReturnCanonical c
    codePC := ?_
    dataPC := childAddresses
    exponentFits := ?_
    stackInput := disjoint stack input
    stackExponent := disjoint stack exponent
    stackOutput := apart.2.1
    stackReturn := apart.1
    stackCode := disjoint stack wrapper
    stackMultiplier := disjoint stack mul
    outputInput := disjoint output input
    outputExponent := disjoint output exponent
    outputReturn := apart.2.2
    outputCode := disjoint output wrapper
    outputMultiplier := disjoint output mul
    stackRead := fun p h => c.stackRead p (stack p h)
    stackWrite := fun p h => c.stackWrite p (stack p h)
    returnRead := fun p h => c.stackRead p ((inside p).2.1 h)
    inputRead := fun p h => c.inputRead p ((inside p).2.2.2 h)
    exponentRead := fun p h => c.exponentRead p ((powerExponentIdentity c) ▸ h)
    outputWrite := fun p h => c.stackWrite p (output p h) }
  · intro p h
    let i := p.toNat - (childCode (powerBase base)).base.toNat
    have count : i < Crypto.Keccak256.byteLength Crypto.Ed25519.FePow.X86_64.instructions := by
      change i < (childCode (powerBase base)).bytes
      change _ ≤ p.toNat ∧ p.toNat < _ + _ at h
      dsimp [i]
      omega
    have address : p = powerBase base + BitVec.ofNat 64 i := by
      change (powerBase base).toNat ≤ p.toNat ∧ _ at h
      exact (address_reconstruct _ _).symm.trans (by
        rw [BitVec.toNat_sub_of_le (show powerBase base ≤ p from h.1)]
        rfl)
    rw [address]
    exact (c.powerCode.code i count).2
  · intro p h
    let i := p.toNat - (childMul (powerBase base)).base.toNat
    have count : i < Crypto.Keccak256.byteLength Crypto.Ed25519.FePow.X86_64.childInstructions := by
      change i < (childMul (powerBase base)).bytes
      change _ ≤ p.toNat ∧ p.toNat < _ + _ at h
      dsimp [i]
      omega
    have address : p = (childMul (powerBase base)).base + BitVec.ofNat 64 i := by
      change (childMul (powerBase base)).base.toNat ≤ p.toNat ∧ _ at h
      exact (address_reconstruct _ _).symm.trans (by
        rw [BitVec.toNat_sub_of_le (show (childMul (powerBase base)).base ≤ p from h.1)])
    rw [address, mulAddress]
    exact (c.multiplierCode.code i count).2
  · change ((powerEntry c.cpu).regs.get .rdi).toNat % 8 = 0
    rw [powerEntry_source c]
    exact Crypto.Ed25519.PointEncode.ARM64.alignedOffset _ _ aligned.input (by decide)
  · intro p h
    rcases h with h | h
    · exact childAddresses p (.inl (.inl h))
    · exact childAddresses p (.inl (.inr (.inl h)))
  · change Crypto.Ed25519.FePow.X86_64.exponentValue (powerEntry c.cpu) < 2 ^ 255
    rw [powerExponentValue c, inverseExponent_value]
    decide

theorem runPower {base : Val} (c : Invocation base) (aligned : PowerAlignment c)
    (env : (powerCaller c aligned).Environment) :
    ∃ out events,
      Crypto.Ed25519.FePow.X86_64.LinkedSchedule (powerBase base)
        (Crypto.Ed25519.FePow.X86_64.callAuthority (powerCaller c aligned)) env 0
        (powerEntry c.cpu) events out ∧
      events.length ≤ Crypto.Ed25519.FePow.X86_64.instructionBound ∧
      (powerCaller c aligned).Result out := by
  obtain ⟨out, events, run, bound, result, _⟩ :=
    Crypto.Ed25519.FePow.X86_64.ambient_result (powerCaller c aligned).clipped env
  exact ⟨out, events, run, bound, result⟩

end Crypto.Ed25519.PointEncode.X86_64
