import Proofs.BlsPairingCheck.ARMMulBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsMillerLoop (Acc)
open EthLib.Cryptography.Bls (Fp12)

open Crypto.BlsFp12MulStandard.ARM64 in
structure MulTable (base : Word) (l : BlsPairingCheck.Layout) (area : Region) (m : Arm64.Memory) : Prop where
  alignedBase : base.toNat % 8 = 0
  validPool : ∀ op, (pool base op).Valid
  alignedPool : ∀ op, (pool base op).base.toNat % 8 = 0
  alignedPC : base.toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  validConstants : (constants base).Valid
  alignedConstants : (constants base).base.toNat % 8 = 0
  validSquare : (squared base).Valid
  code : ∀ p, internal l area p → ¬codeMember base p
  constant : ∀ p, internal l area p → ¬constantMember base p
  reads : ∀ p, constantMember base p → m.canRead p 1 = true
  values : ∀ n : Arm64.Memory, (∀ p, constantMember base p → n.cells p = m.cells p) → ConstantValues base n

def MulData (start : Arm64.State) (l : Layout) :=
  MulTable (mulBase start.pc) l (stack start).full (memory start)

theorem ChildEntry.mul_invocation {f g : Fp12} (h : ChildEntry start l i k .mul s)
    (data : MulData start l) (v : Travel start l s)
    (left : Acc (memory s) l.work f) (right : Acc (memory s) l.queue g) :
    ∃ c : BlsFp12MulStandard.ARM64.Invocation (mulBase start.pc), c.cpu = s := by
  have a : MulArgs l s := h.args
  obtain ⟨b,d⟩ := h.mul_bounds
  exact ⟨⟨s,h.target,h.live,data.alignedBase,data.validPool,data.alignedPool,data.alignedPC,
    h.spAligned,h.link.symm ▸ h.returned,b.inputAligned,d.inputAligned,b.outputAligned,
    h.space (by change 2992 ≤ 3760;decide),b.input,d.input,b.output,b.separate,d.separate,b.inputStack,
    d.inputStack,b.outputStack,data.validCode,fun j => h.placed (.mul j),
    data.validConstants,data.alignedConstants,data.validSquare,
    (fun p hit => data.code p (h.mul_writes _ p hit)),
    (fun p hit => data.constant p (h.mul_writes _ p hit)),
    b.readInput,d.readInput,b.readOutput,b.writeOutput,b.readStack,b.writeStack,
    (fun p hit => v.reads p (data.reads p hit)),a.canonical_input left,a.canonical_other right,
    data.values (memory s) (fun p hit => v.kept p (fun w => data.constant p w hit))⟩,rfl⟩

#print axioms ChildEntry.mul_invocation

end Crypto.BlsPairingCheck.ARM64
