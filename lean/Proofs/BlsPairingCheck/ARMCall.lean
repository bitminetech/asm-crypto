import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.ARMCode
import Proofs.BlsMillerLoop.ARMCarry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch)
open Crypto.BlsMillerLoop.ARM64 (entered call_sp)

variable {s t start : Arm64.State} {l : Layout} {i k : Nat} (base : Word) (site : Nat) (delta : Int)

theorem transfer (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 site) :
    Crypto.ChaCha20.ARM64.execute (call site delta) s =
      entered base site delta s :=
  BlsMillerLoop.ARM64.call_effect _ _ _ _ pc

theorem dispatch (same : t.mem = s.mem)
    (st : Stack) : Dispatch st (memory s) (memory (entered base site delta t)) := by
  intro p _
  change t.mem.cells p = s.mem.cells p
  rw [same]

theorem G1Args.called (h : G1Args l i k s) :
    G1Args l i k (entered base site delta s) :=
  ⟨h.input,h.output⟩

theorem G2Args.called (h : G2Args l i k s) :
    G2Args l i k (entered base site delta s) :=
  ⟨h.input,h.output⟩

theorem MillerArgs.called (h : MillerArgs l k s) :
    MillerArgs l k (entered base site delta s) :=
  ⟨h.output,h.input,h.count,h.pool⟩

theorem ConjArgs.called (h : ConjArgs l s) :
    ConjArgs l (entered base site delta s) :=
  ⟨h.input,h.output⟩

theorem MulArgs.called (h : MulArgs l s) :
    MulArgs l (entered base site delta s) :=
  ⟨h.left,h.right,h.output⟩

theorem FinalArgs.called (h : FinalArgs l s) :
    FinalArgs l (entered base site delta s) :=
  ⟨h.input,h.work,h.output⟩

#print axioms transfer
#print axioms dispatch
#print axioms G1Args.called
#print axioms G2Args.called
#print axioms MillerArgs.called
#print axioms ConjArgs.called
#print axioms MulArgs.called
#print axioms FinalArgs.called

end Crypto.BlsPairingCheck.ARM64
