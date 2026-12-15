import Proofs.BlsAggregateKeys.ARMIteration

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_write caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents writeWords_canRead)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Double (pointRegion)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

structure Resources (s : State) extends LoopResources s where
  live : s.status = .Running
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  inputRead : ∀ x, (header s).region.Contains x → s.mem.canRead x 1 = true
  outputWrite : ∀ x, (output s).Contains x → s.mem.canWrite x 1 = true
  poolRead : ∀ x, (oneLiteral s.pc).Contains x → s.mem.canRead x 1 = true
  one : literal s.mem (oneLiteral s.pc).base

variable {s t : State}

theorem Resources.capture (r : Resources s) :
    Captured s (afterCapture s) ∧
    LinkedExecution (imageAt s.pc) s (captureEvents s.pc s.sp (listBase s) (decide ((header s).count = 0)))
      (afterCapture s) := by
  have g := r.placed.good
  have aligned := r.addition.aligned
  have fa := BlsG1Double.ARM64.aligned_sub s.sp 96#64 (beq_iff_eq.mp aligned) (by decide)
  have fit : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 3168 - 96 + 96 ≤ 3168;decide
  have w (i : Fin 12) :
      s.mem.canWrite (s.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have bound : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by change _ ≤ 96;omega
    have ok := caller_region_write _ _ (g.extent _ _ fit)
      (fun x hit => r.addition.writeStack x (g.inside _ _ fit x hit)) _ _ bound
    change s.mem.canWrite ((layoutAt s).savedArea.base + _) 8 = true at ok
    rw [g.saved_eq] at ok
    exact ok
  have read (off : Nat) (h : off+8 ≤ 24) :
      (frameMem s 96#64).canRead (listBase s + BitVec.ofNat 64 off) 8 = true := by
    have size : 24 ≤ (header s).region.bytes :=
      Nat.le_trans r.placed.input.afterHeader (Nat.le_trans (Nat.le_add_right _ _) r.placed.input.fits)
    have pre := caller_region_read _ _ r.placed.input.valid r.inputRead off 8 (h.trans size)
    unfold frameMem
    exact writeWords_canRead _ _ _ _ _ _ pre
  have a := capture_effect s (intact s r.placed) aligned fa w (read 8 (by decide)) (read 16 (by decide))
  have path := capture_path rfl r.code r.live a
  rw [capture_observations s (intact s r.placed) aligned fa w
    (read 8 (by decide)) (read 16 (by decide))] at path
  exact ⟨a,path⟩

theorem Resources.empty (r : Resources s) (nil : (header s).count = 0) :
    ∃ u, LinkedExecution (imageAt s.pc) s
      (captureEvents s.pc s.sp (listBase s) true ++ emptyTrace (s.pc+328#64) (s.sp-528#64)) u ∧
      Returning s 9#64 u := by
  obtain ⟨c,path⟩ := r.capture
  simp only [nil,decide_true,eq_self] at path
  have atEmpty := c.pc
  rw [if_pos nil] at atEmpty
  obtain ⟨status,sp,mem,live,pc⟩ := empty_effect (afterCapture s)
  have run := segment fragments.2.2.2.2.2.2.2.2.2.2.2 atEmpty (path.keeps_code r.code)
    (live.trans (c.live.trans r.live))
  rw [empty_events,atEmpty,c.stack] at run
  have all := path.append run
  refine ⟨_,all,⟨⟨_,all⟩,sp.trans c.stack,live.trans (c.live.trans r.live),?_⟩,?_,status⟩
  · rw [mem,c.memory];exact Preserves.refl _ _
  · rw [pc,atEmpty];bv_omega

theorem Resources.start (r : Resources s) (nonzero : (header s).count ≠ 0) :
    LinkedExecution (imageAt s.pc) s
      (captureEvents s.pc s.sp (listBase s) false ++ decodedEvents setup (afterCapture s))
      (prepared (afterCapture s)) ∧
    Ready s 0 (list s) G1.zero (prepared (afterCapture s)) ∧
    InitGrants (runDecoded [firstKey] (afterCapture s)) := by
  obtain ⟨c,path⟩ := r.capture
  rw [decide_eq_false nonzero] at path
  have pc := c.pc
  rw [if_neg nonzero] at pc
  have sp : (afterCapture s).sp = (layoutAt s).low := c.stack
  have read (i : Nat) (h : i < 6) :
      (afterCapture s).mem.canRead (s.pc + 30512#64 + BitVec.ofNat 64 (8 * i)) 8 = true :=
    keeps_read path _ _ (caller_region_read _ _ r.placed.pool r.poolRead _ _
      (by change 8 * i + 8 ≤ 48;omega))
  have write (off : Nat) (fit : off+48 ≤ 384) (i : Nat) (h : i < 6) :
      (afterCapture s).mem.canWrite ((afterCapture s).sp + BitVec.ofNat 64 off +
        BitVec.ofNat 64 (8 * i)) 8 = true := by
    rw [sp]
    have w := r.placed.good.window off 48 fit
    exact keeps_write path _ _ (caller_region_write _ _ w.1
      (fun x hit => r.addition.writeStack x (r.placed.good.inside _ _ r.placed.good.workspace_fits x
        (w.2 x hit))) _ _ (by change 8 * i + 8 ≤ 48;omega))
  obtain ⟨mem,stack,site,live,out,key,num,init⟩ := prepare_effect (afterCapture s) s.pc pc
    (by rw [sp];have z := init_space (f := layoutAt s) (h := header s) (out := output s) (one := oneLiteral s.pc) r.placed;exact z)
    (fun i h => ⟨read i h,by simpa using write 0 (by decide) i h⟩)
    (fun i h => ⟨read i h,write 48 (by decide) i h⟩)
    (fun i => write 96 (by decide) _ i.isLt)
  have running := live.trans (c.live.trans r.live)
  have run := init_path s.pc _ (path.keeps_code r.code) pc running
  have full := path.append run
  rw [sp,c.memory] at mem
  obtain ⟨frame,value⟩ := started s r.placed r.one _ mem
  refine ⟨full,⟨⟨⟨_,full⟩,stack.trans c.stack,running,frame⟩,site,
    ⟨out.trans c.output,?_,num.trans c.count⟩,rfl,value⟩,init⟩
  rw [key,c.source,c.offset]
  simp [Header.slot,Crypto.HMACSHA256.regionSlice,Header.region,header,Header.read]

end Crypto.BlsAggregateKeys.ARM64
