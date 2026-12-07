import Proofs.BlsPsi.RISCVNormalizationReplay
import Proofs.BlsPsi.RISCVConjugateStage

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp2Mul.RISCV64 (loopTrace copy_six)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy source target)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)

def oneReady (s : CPU) := runDecoded oneArguments s
def oneCopied (s : CPU) := runCopy (oneReady s) 6
def zeroReady (s : CPU) := runDecoded zeroArguments (oneCopied s)
def normalizedCPU (s : CPU) := clearMany (zeroReady s) 6

def normalizeTrace (s : CPU) : List (List Access) :=
  observations oneArguments s ++ loopTrace (oneReady s) 6 ++
    observations zeroArguments (oneCopied s) ++ zeroSchedule (s.pc+42#64) (s.reg 2+240#64) 6

structure NormalizedCandidate {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  path : Replay riscvInstructions base s (normalizeTrace s) (normalizedCPU s)
  pc : (normalizedCPU s).pc = base+226#64
  kept : CoordinateKept s (normalizedCPU s)
  low : (oneCopied s).mem = copyWords s.mem (copyTemporary c.cpu).base (oneArea base).base 6
  high : (normalizedCPU s).mem = writeWords (oneCopied s).mem (negOutput c.cpu).base (fun _ => 0#64) 6
  context : Context c (normalizedCPU s)
  oneRights : CopyLoopRights c (oneReady s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem normalized_candidate {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+172#64) (sp : s.reg 2 = c.cpu.reg 2-400#64) :
    NormalizedCandidate c s := by
  let a := oneReady s
  let b := oneCopied s
  let z := zeroReady s
  let t := normalizedCPU s
  have args := one_arguments s
  have src : source a = (oneArea base).base := args.1.trans (by
    rw [pc,oneArea,BitVec.add_assoc,BitVec.add_assoc]; rfl)
  have dst : target a = (copyTemporary c.cpu).base := args.2.1.trans (temp_base (c := c) sp).symm
  have srcShape : copiedRegion (source a) 6 = oneArea base := by rw [src]; rfl
  have dstShape : copiedRegion (target a) 6 = copyTemporary c.cpu := by rw [dst]; rfl
  have inside (p : Addr) (h : (copyTemporary c.cpu).Contains p) : (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1840+48 ≤ 2048; decide) p h
  have rights : CopyLoopRights c a := by
    refine ⟨srcShape.symm ▸ c.oneInput.extent,dstShape.symm ▸ copy_temp_valid c,?_,?_,?_⟩
    · rw [srcShape,dstShape]
      exact fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inr (.inl h.2))))
    · intro i fits; rw [src]
      exact range_read c.oneInput.extent c.oneInput.aligned (fun p h => c.readConstants p (.inr (.inl h)))
        (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
    · intro i fits; rw [dst]
      exact range_write (copy_temp_valid c) (slice_aligned c 1840 (by decide) (by decide))
        (fun p h => c.writeStack p (inside p h)) (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  have p0 := initial_one_replay ctx pc
  have aPC : a.pc = base+190#64 := args.2.2.2.1.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have p1 := copy_replay .one (ctx.advance p0) aPC args.2.2.1 rights 6 (by decide)
  have copy := copy_six a args.2.2.1 rights.targetValid rights.sourceValid (.inr rights.disjoint) 6 (by decide)
  have bPC : b.pc = base+208#64 := copy.pc.trans (by rw [if_pos rfl,aPC,BitVec.add_assoc]; rfl)
  have bSP : b.reg 2 = s.reg 2 := copy.stack.trans args.2.2.2.2.2
  have p2 := initial_zero_replay ((ctx.advance p0).advance p1) bPC
  have zArgs := zero_arguments b
  have zPC : z.pc = s.pc+42#64 := zArgs.2.2.1.trans (by rw [bPC,pc,BitVec.add_assoc,BitVec.add_assoc]; rfl)
  have zSP : z.reg 30 = s.reg 2+240#64 := zArgs.1.trans (congrArg (· + 240#64) bSP)
  have zDst : z.reg 30 = (negOutput c.cpu).base := by
    rw [zSP,sp]
    change c.cpu.reg 2-400#64+240#64 = c.cpu.reg 2-2048#64+1888#64
    bv_omega
  have writes (i : Nat) (room : i < 6) :
      (Access.write (z.reg 30 + BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true := by
    rw [zDst]
    have valid : (negOutput c.cpu).Valid :=
      regionSlice_valid _ _ _ (frame_valid c) (by change 1888+48 ≤ 2048; decide)
    exact range_write valid (slice_aligned c 1888 (by decide) (by decide))
      (fun p h => c.writeStack p (regionSlice_inside _ _ _ (frame_valid c) (by change 1888+48 ≤ 2048; decide) p h))
      (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  have zPC' : z.pc = base+214#64 := zPC.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have p3 := zero_many_replay (((ctx.advance p0).advance p1).advance p2) zPC' zArgs.2.1 writes 6 (by decide)
  have cleared : Cleared z t 6 := cleared_many z zArgs.2.1 6 (by decide)
  have path : Replay riscvInstructions base s (normalizeTrace s) t := by
    change Replay riscvInstructions base z (zeroSchedule z.pc (z.reg 30) 6) t at p3
    rw [zPC,zSP] at p3
    simpa only [normalizeTrace,List.append_assoc] using normalize_append p0 (normalize_append p1 (normalize_append p2 p3))
  have controlled : CoordinateKept s t := by
    intro r h
    have zPreserves : z.reg r = b.reg r := by
      apply run_keeps_register
      simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have aPreserves : a.reg r = s.reg r := by
      apply run_keeps_register
      simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have notCounter : r ≠ 7 := by intro q; subst r; exact (by decide : (7 : Reg) ∉ coordinateRegs) h
    have notTarget : r ≠ 30 := by intro q; subst r; exact (by decide : (30 : Reg) ∉ coordinateRegs) h
    exact (cleared.stable r notCounter notTarget).trans (zPreserves.trans ((copy_loop_keeps a 6 r h).trans aPreserves))
  refine ⟨path,cleared.pc.trans (by rw [if_pos rfl,zPC',BitVec.add_assoc]; rfl),controlled,?_,?_,ctx.advance path,rights⟩
  · change b.mem = _
    have aMem : a.mem = s.mem := args.2.2.2.2.1
    rw [show b.mem = _ from copy.memory,src,dst,aMem]
  · change t.mem = _
    have zMem : z.mem = b.mem := zArgs.2.2.2.1
    rw [cleared.memory,zDst,zMem]

end Crypto.BlsPsi.RISCV64
