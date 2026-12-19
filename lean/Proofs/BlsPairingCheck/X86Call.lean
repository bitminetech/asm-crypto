import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsPairingCheck.X86Code
import Proofs.BlsMillerLoop.X86Carry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch)
open Crypto.BlsMillerLoop.X86_64 (entered call_sp)
open Crypto.X86_64 (byteView_write64 read64_write64)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)


variable {s t start : X86.Cpu} {l : Layout} {i k : Nat} (base : Word) (site : Nat) (delta : Int)

theorem transfer (s : X86.Cpu) (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none) (safe : canonical (base + BitVec.ofInt 64 delta) = true) :
    X86.step (call site delta) s =
      entered base site delta s :=
  BlsMillerLoop.X86_64.call_effect _ _ _ _ pc live safe

theorem dispatch (same : t.mem = s.mem) (sp : t.regs.get .rsp = (stack start).body)
    (fits : (stack start).fits) :
    Dispatch (stack start) (memory s) (memory (entered base site delta t)) := by
  have valid : (X86_64.stack start).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid fits) (by exact Nat.le_trans (by decide : 3624+8 ≤ 3688) (Nat.le_refl _))
  intro p away
  change (Crypto.X86_64.byteView (t.mem.writeSize .q (t.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (site+5)))).cells p = _
  rw [same,sp,byteView_write64]
  apply write64_cells_outside
  exact caller_outside_delta _ valid p away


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

end Crypto.BlsPairingCheck.X86_64
