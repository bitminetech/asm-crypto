import Proofs.Secp256k1LiftX.X86Selection
import Proofs.Secp256k1LiftX.X86Accept
import Proofs.Secp256k1LiftX.Output

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)

theorem Invocation.output_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u (selectedSlots (keyX s) (matchesTag s)))
    (site : u.rip = base + 526#64) :
    ∃ t events, LinkedReplay (family base) a u events t ∧ Recorded base a s outputActions events ∧
      Engine base s t (finalSlots (keyX s) (matchesTag s)) ∧ t.regs.get .rax = 0#64 ∧ t.rip = base + 563#64 := by
  obtain ⟨r1,e1,p1⟩ := c.copy_path path e false (by intro h; cases h) site
  have h1 := ActionEvents.block (a := a) (.copy false) 558 e.regs site e1.regs p1
  obtain ⟨r2,e2,status,p2⟩ := c.accept (path.append r1) e1 p1
  have h2 := ActionEvents.block (a := a) .success 563 e1.regs p1 e2.regs p2
  exact ⟨_,_,r1.append r2,.cons h1 (.single h2),e2,status,p2⟩

theorem Invocation.success_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u) (e : Engine base s u (throughRoot (keyX s)))
    (site : u.rip = base + 331#64) :
    ∃ t events, LinkedReplay (family base) a u events t ∧
      Recorded base a s (parityActions (matchesTag s) ++ (if matchesTag s then [] else negateActions) ++ outputActions) events ∧
      Engine base s t (finalSlots (keyX s) (matchesTag s)) ∧ t.regs.get .rax = 0#64 ∧ t.rip = base + 563#64 := by
  obtain ⟨v,tr1,r1,h1,e1,p1⟩ := c.test_parity path e site
  have path1 := path.append r1
  obtain ⟨w,tr2,r2,h2,e2,p2⟩ := c.select_y (matchesTag s) path1 e1 p1
  obtain ⟨t,tr3,r3,h3,e3,ok,p3⟩ := c.output_path (path1.append r2) e2 p2
  exact ⟨_,_,(r1.append r2).append r3,(h1.append h2).append h3,e3,ok,p3⟩

end Crypto.Secp256k1.LiftX.X86_64
