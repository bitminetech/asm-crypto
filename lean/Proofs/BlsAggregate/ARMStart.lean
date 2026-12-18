import Proofs.BlsAggregate.ARMResources

set_option maxRecDepth 22000
set_option maxHeartbeats 3400000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (caller_region_write caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (G1)

variable {o s : State}

theorem Resources.write (r : Resources o) (reach : Reached o s)
    (off n : Nat) (fit : off+8*n ≤ 864) (i : Fin n) :
    s.mem.canWrite ((layoutAt o).low + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  obtain ⟨_,path⟩ := reach
  have w := r.placed.good.window off (8*n) fit
  exact keeps_write path _ _ (caller_region_write _ _ w.1
    (fun x hit => r.writeStack x (r.placed.good.inside _ _ r.placed.good.workspace_fits x
      (w.2 x hit))) _ _ (by change 8 * i.val + 8 ≤ 8*n;omega))

theorem Resources.copy (r : Resources o) (reach : Reached o s) (off : Nat) (fit : off+48 ≤ 864) :
    CopyReady s (o.pc + 30864#64) ((layoutAt o).low + BitVec.ofNat 64 off) 3 := by
  have w := r.placed.window off 48 fit
  refine ⟨r.placed.poolValid,w.1,w.2,?_,r.write reach off 6 fit⟩
  obtain ⟨_,path⟩ := reach
  intro i
  exact keeps_read path _ _ (caller_region_read _ _ r.placed.pool r.poolRead _ _
    (by change 8 * i.val + 8 ≤ 48;have : i.val < 6 := i.isLt;omega))

theorem Resources.init (r : Resources o) (reach : Reached o s)
    (sp : s.sp = (layoutAt o).low) (pc : s.pc = o.pc + 52#64) (live : s.status = .Running) :
    InitGrants o.pc s := by
  have cx : CopyReady s (o.pc+30864#64) (OneSite.infinityX.dest s) 3 := by
    change CopyReady s _ (s.sp + 0#64) _
    rw [sp]
    exact r.copy reach 0 (by decide)
  have x := write_one .infinityX o.pc s pc cx
  have rX : Reached o (putX s) := reach.more (segment (off := 52) (ops := OneSite.infinityX.code)
    (by decide +kernel) pc (reach.code r.toLoopResources) (x.live.trans live))
  have spX : (putX s).sp = (layoutAt o).low := x.stack.trans sp
  have pcX : (putX s).pc = o.pc + 88#64 := by rw [putX,x.pc,pc,BitVec.add_assoc];rfl
  have clear : canClear (putX s) .infinityX := by
    unfold canClear
    rw [spX]
    exact r.write rX 48 6 (by decide)
  have xz := zero_output .infinityX (putX s) clear
  have next : (initX s).pc = o.pc + 104#64 := by
    rw [initX,xz.2.1,pcX]
    simp only [BitVec.add_assoc]
    rfl
  have run : (initX s).status = .Running := xz.2.2.2.1.trans (x.live.trans live)
  have rZ : Reached o (initX s) := rX.more (segment (off := 88) (ops := zeroCode .infinityX)
    (by decide +kernel) pcX (rX.code r.toLoopResources) run)
  have spZ : (initX s).sp = (layoutAt o).low := xz.2.2.1.trans spX
  have cy : CopyReady (initX s) (o.pc+30864#64) (OneSite.infinityY.dest (initX s)) 3 := by
    change CopyReady _ _ ((initX s).sp + 96#64) _
    rw [spZ]
    exact r.copy rZ 96 (by decide)
  have y := write_one .infinityY o.pc (initX s) next cy
  have rY : Reached o (putY s) := rZ.more (segment (off := 104) (ops := OneSite.infinityY.code)
    (by decide +kernel) next (rZ.code r.toLoopResources) (y.live.trans run))
  have spY : (putY s).sp = (layoutAt o).low := y.stack.trans spZ
  refine ⟨cx,clear,cy,?_⟩
  unfold canClear
  rw [spY]
  exact r.write rY 144 18 (by decide)

theorem Resources.start (r : Resources o) (reach : Reached o s) (capt : Captured o s)
    (ne : (header o).count ≠ 0) :
    InitGrants o.pc (starting s) ∧ LinkedExecution (imageAt o.pc) s (decodedEvents setup s) (prepared s) ∧
    RoundReady o 0 (entries o) G1.zero (prepared s) := by
  have pc := capt.pc
  rw [if_neg ne] at pc
  obtain ⟨_,_,_,_,sp,p,l⟩ := first_effect s
  have live := l.trans (capt.live.trans r.live)
  have first : Reached o (starting s) := reach.more (segment (off := 48) (ops := [firstSignature])
    (by decide +kernel) pc (reach.code r.toLoopResources) live)
  have pos : (starting s).pc = o.pc + 52#64 := by rw [starting,p,pc,BitVec.add_assoc];rfl
  have init := r.init first (sp.trans capt.stack) pos live
  have ready := prepare_effect o s capt ne init
  exact ⟨init,init_path _ _ (reach.code r.toLoopResources) pc (ready.live.trans r.live),
    RoundReady.start r.placed r.one capt ready r.live⟩

#print axioms Resources.write
#print axioms Resources.copy
#print axioms Resources.init
#print axioms Resources.start

end Crypto.BlsAggregate.ARM64
