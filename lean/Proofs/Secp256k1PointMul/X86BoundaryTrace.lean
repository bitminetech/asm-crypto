import Proofs.Secp256k1PointMul.X86Finish
import Proofs.Secp256k1PointMul.X86PublicFragments

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointAdd.X86_64 (CopyLayout copies source destination copy_data)
open Crypto.Poly1305.X86_64 (dataEvents return_observations)

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rdx = t.regs.get .rdx
  scalar : s.regs.get .rsi = t.regs.get .rsi
  point : s.regs.get .rdi = t.regs.get .rdi
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

private theorem copy_public {off : Nat} (shape : CopyLayout) (n : Nat) {s t : Cpu}
    (check : checkFragment off (copies shape n) = true) (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (outS : (execute (copies shape n) s).ms = none) (outT : (execute (copies shape n) t).ms = none)
    (sameSource : s.regs.get shape.fromReg = t.regs.get shape.fromReg)
    (into : s.regs.get shape.toReg = t.regs.get shape.toReg) :
    parentTrace (copies shape n) s = parentTrace (copies shape n) t := by
  apply fragment_public_of_defined check pc outS outT (copy_data shape n s liveS)
  simpa only [source, destination, sameSource, into] using copy_data shape n t liveT

private theorem zero_public {pcOff : Nat} (off : Nat) {s t : Cpu}
    (check : checkFragment pcOff (zeroCoordinate off) = true) (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (outS : (execute (zeroCoordinate off) s).ms = none) (outT : (execute (zeroCoordinate off) t).ms = none)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace (zeroCoordinate off) s = parentTrace (zeroCoordinate off) t := by
  apply fragment_public_of_defined check pc outS outT (zero_data s liveS off 4)
  simpa only [← stack] using zero_data t liveT off 4

theorem entry_public {base : Val} {a b : Authority} {s t : Cpu} (c : Invocation base a s)
    (d : Invocation base b t) (same : SamePublic s t) :
    entryEvents s = entryEvents t ∧ RegisterFrame (entered s) (entered t) := by
  obtain ⟨ss, spc, _, _⟩ := save_entry c
  obtain ⟨st, tpc, _, _⟩ := save_entry d
  obtain ⟨ps, ppc, prs, _⟩ := point_pointers c
  obtain ⟨pt, qpc, prt, _⟩ := point_pointers d
  obtain ⟨cs, cpc, _, _⟩ := copy_initial c
  obtain ⟨ct, dpc, _, _⟩ := copy_initial d
  obtain ⟨xs, xpc, xrs, _, _, _⟩ := zero_initial_x c
  obtain ⟨xt, ypc, xrt, _, _, _⟩ := zero_initial_x d
  obtain ⟨os, opc, _, _⟩ := copy_initial_y c
  obtain ⟨ot, rpc, _, _⟩ := copy_initial_y d
  obtain ⟨zs, zpc, _, _, _, _⟩ := zero_initial_z c
  obtain ⟨zt, wpc, _, _, _, _⟩ := zero_initial_z d
  obtain ⟨es, _, _, ers, _⟩ := entered_boundary c
  obtain ⟨et, _, _, ert, _⟩ := entered_boundary d
  have shared (u v : Cpu) (hu : u.regs.get .rsp = s.regs.get .rsp - 344#64)
      (hv : v.regs.get .rsp = t.regs.get .rsp - 344#64) :
      u.regs.get .rsp = v.regs.get .rsp := hu.trans ((congrArg (· - 344#64) same.stack).trans hv.symm)
  have save : parentTrace saveCode s = parentTrace saveCode t := by
    apply fragment_public_of_defined boundary_checked.1 (c.pc.trans d.pc.symm) ss.live st.live (save_data s c.live)
    simpa only [← same.stack] using save_data t d.live
  have ptr : parentTrace enterPointers (savedCPU s) = parentTrace enterPointers (savedCPU t) :=
    fragment_public_of_defined boundary_checked.2.1 (spc.trans tpc.symm) ps.live pt.live
      (show dataEvents enterPointers (savedCPU s) = some [] from rfl)
      (show dataEvents enterPointers (savedCPU t) = some [] from rfl)
  have cp := copy_public copyInputLayout 12 boundary_checked.2.2.1 (ppc.trans qpc.symm) ps.live pt.live
    cs.live ct.live (prs.point.trans (same.point.trans prt.point.symm)) (shared _ _ ps.stack pt.stack)
  have x := zero_public 0 boundary_checked.2.2.2.1 (cpc.trans dpc.symm) cs.live ct.live xs.live xt.live
    (shared _ _ cs.stack ct.stack)
  have y := copy_public copyOneLayout 4 boundary_checked.2.2.2.2.1 (xpc.trans ypc.symm) xs.live xt.live
    os.live ot.live (xrs.pool.trans xrt.pool.symm) (shared _ _ xs.stack xt.stack)
  have z := zero_public 64 boundary_checked.2.2.2.2.2.1 (opc.trans rpc.symm) os.live ot.live zs.live zt.live
    (shared _ _ os.stack ot.stack)
  have seed : parentTrace seedIndex (zeroZ s) = parentTrace seedIndex (zeroZ t) :=
    fragment_public_of_defined boundary_checked.2.2.2.2.2.2.1 (zpc.trans wpc.symm) es.live et.live
      (show dataEvents seedIndex (zeroZ s) = some [] from rfl) (show dataEvents seedIndex (zeroZ t) = some [] from rfl)
  refine ⟨?_, ⟨(shared _ _ es.stack et.stack).symm, ert.output.trans (same.output.symm.trans ers.output.symm),
    ert.scalar.trans (same.scalar.symm.trans ers.scalar.symm), ert.pool.trans ers.pool.symm⟩⟩
  simp only [entryEvents, zeroZEvents, oneYEvents, zeroXEvents, copiedEvents, pointedEvents, copyInput, copyOne,
    save, ptr, cp, x, y, z, seed]

theorem finish_public {base : Val} {s t : Cpu} (same : RegisterFrame s t)
    (pcS : s.rip = base + 378#64) (pcT : t.rip = base + 378#64)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (outPCs : (stored s).rip = base + 484#64) (outPCt : (stored t).rip = base + 484#64)
    (outSP : (stored s).regs.get .rsp = (stored t).regs.get .rsp)
    (savedS : (stored s).ms = none) (savedT : (stored t).ms = none)
    (finalS : (returned s).ms = none) (finalT : (returned t).ms = none) :
    finishEvents s = finishEvents t := by
  have cp := copy_public copyOutputLayout 12 boundary_checked.2.2.2.2.2.2.2.1 (pcS.trans pcT.symm)
    liveS liveT savedS savedT same.stack.symm same.output.symm
  have tail : parentTrace restoreCode (stored s) = parentTrace restoreCode (stored t) := by
    apply fragment_public_of_defined boundary_checked.2.2.2.2.2.2.2.2 (outPCs.trans outPCt.symm)
      finalS finalT (restore_observations _ savedS)
    simpa only [← outSP] using restore_observations _ savedT
  simp only [finishEvents, copyOutput, cp, tail]

end Crypto.Secp256k1.PointMul.X86_64
