import Proofs.Secp256k1LiftX.RISCVSelection
import Proofs.Secp256k1LiftX.RISCVAccept
import Proofs.Secp256k1LiftX.Output

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)

theorem Invocation.output_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u (selectedSlots (keyX s) (matchesTag s)))
    (site : u.pc = base + 648#64) :
    ∃ t events, Replay (imagesAt base) u events t ∧ Recorded base s outputActions events ∧
      Engine base s t (finalSlots (keyX s) (matchesTag s)) ∧ t.reg 10 = 0#64 ∧ t.pc = base + 682#64 := by
  obtain ⟨r1,e1,p1⟩ := c.copy_path path e false (by intro h; cases h) site
  have h1 := ActionEvents.block (.copy false) 680 e.regs site e1.regs p1
  obtain ⟨r2,e2,status,p2⟩ := c.accept (path.append r1) e1 p1
  have h2 := ActionEvents.block .success 682 e1.regs p1 e2.regs p2
  exact ⟨_,_,r1.append r2,.cons h1 (.single h2),e2,status,p2⟩

theorem Invocation.success_path {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u) (e : Engine base s u (throughRoot (keyX s)))
    (site : u.pc = base + 566#64) :
    ∃ t events, Replay (imagesAt base) u events t ∧
      Recorded base s (parityActions (matchesTag s) ++ (if matchesTag s then [] else negateActions) ++ outputActions) events ∧
      Engine base s t (finalSlots (keyX s) (matchesTag s)) ∧ t.reg 10 = 0#64 ∧ t.pc = base + 682#64 := by
  obtain ⟨v,tr1,r1,h1,e1,p1⟩ := c.test_parity path e site
  have path1 := path.append r1
  obtain ⟨w,tr2,r2,h2,e2,p2⟩ := c.select_y (matchesTag s) path1 e1 p1
  obtain ⟨t,tr3,r3,h3,e3,ok,p3⟩ := c.output_path (path1.append r2) e2 p2
  exact ⟨_,_,(r1.append r2).append r3,(h1.append h2).append h3,e3,ok,p3⟩

end Crypto.Secp256k1.LiftX.RISCV64
