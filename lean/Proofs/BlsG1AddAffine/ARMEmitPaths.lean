import Proofs.BlsG1AddAffine.ARMEmission
import Proofs.BlsG1AddAffine.ARMLocalPath
import Proofs.BlsG1AddAffine.ARMReturn
import Proofs.BlsG1AddAffine.CopyValues

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay run_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords prefix_subset slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (Words)

private theorem copy_ready (s : State) (src dst : Region) (n : Nat)
    (sourceSize : src.bytes = 8 * (2*n)) (destSize : dst.bytes = 8 * (2*n))
    (vs : src.Valid) (vd : dst.Valid) (disjoint : dst.Disjoint src)
    (read : ∀ p, src.Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, dst.Contains p → s.mem.canWrite p 1 = true) :
    CopyReady s src.base dst.base n := by
  have rs : copiedRegion src.base (2*n) = src := by cases src; simp_all [copiedRegion]
  have rd : copiedRegion dst.base (2*n) = dst := by cases dst; simp_all [copiedRegion]
  refine ⟨rs.symm ▸ vs, rd.symm ▸ vd, ?_, ?_, ?_⟩
  · rw [rs,rd]; exact disjoint
  · intro i
    exact caller_region_read _ _ vs read _ _ (by rw [sourceSize]; have := i.isLt; omega)
  · intro i
    exact caller_region_write _ _ vd write _ _ (by rw [destSize]; have := i.isLt; omega)

private theorem generic_ready {base : Word} (c : Invocation base) {s : State} {off : Nat}
    (ready : AtWrapper base c.cpu s off) :
    CopyReady s (s.sp+480#64) (s.readReg64 .x19) 9 := by
  let src := slice (workRegion (layout c.cpu)) 480 144
  let dst := pointRegion (layout c.cpu).destination
  have inside (p : Word) (hit : src.Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (slice_inside _ _ _ (layout_valid c).work (by decide : 480+144 ≤ 624)
      (by decide) p hit)
  rw [ready.pointers.work,ready.pointers.dst]
  exact copy_ready s src dst 9 rfl rfl
    (slice_valid _ _ _ (layout_valid c).work (by decide : 480+144 ≤ 624) (by decide))
    c.outputValid (fun p h => c.stackOutput p ⟨inside p h.2,h.1⟩)
    (fun p h => ready.context.readable _ _ (c.readStack p (inside p h)))
    (fun p h => ready.context.writable _ _ (c.writeOutput p h))

private theorem direct_affine_ready {base : Word} (c : Invocation base) {s : State} {off : Nat}
    (ready : AtWrapper base c.cpu s off) :
    CopyReady s (s.readReg64 .x21) (s.readReg64 .x19) 6 := by
  let src := inputRegion (layout c.cpu) true
  let dst := slice (pointRegion (layout c.cpu).destination) 0 96
  have inside (p : Word) (hit : dst.Contains p) : (pointRegion (layout c.cpu).destination).Contains p :=
    slice_inside _ _ _ c.outputValid (by decide : 0+96 ≤ 144) (by decide) p hit
  rw [ready.pointers.second,ready.pointers.dst]
  have path := copy_ready s src dst 6 rfl rfl (c.sourceValid true)
    (slice_valid _ _ _ c.outputValid (by decide : 0+96 ≤ 144) (by decide))
    (fun p h => c.outputAffine p ⟨inside p h.1,h.2⟩)
    (fun p h => ready.context.readable _ _ (c.readSource true p h))
    (fun p h => ready.context.writable _ _ (c.writeOutput p (inside p h)))
  simpa [dst, slice] using path

theorem output_word_slice {base : Word} (c : Invocation base) {s : State}
    (readable : ∀ p, c.cpu.mem.canRead p 1 = true → s.mem.canRead p 1 = true)
    (writable : ∀ p, c.cpu.mem.canWrite p 1 = true → s.mem.canWrite p 1 = true)
    (offset : Nat) (fits : offset + 48 ≤ 144) :
    CopyReady s (onePool base).base ((layout c.cpu).destination + BitVec.ofNat 64 offset) 3 := by
  let dst := slice (pointRegion (layout c.cpu).destination) offset 48
  have inside (p : Word) (hit : dst.Contains p) : (pointRegion (layout c.cpu).destination).Contains p :=
    slice_inside _ _ _ c.outputValid fits (by decide) p hit
  exact copy_ready s (onePool base) dst 3 rfl rfl c.oneValid
    (slice_valid _ _ _ c.outputValid fits (by decide))
    (fun p h => c.outOne p ⟨inside p h.1,h.2⟩)
    (fun p h => readable _ (c.readOne p h))
    (fun p h => writable _ (c.writeOutput p (inside p h)))

private theorem can_return_of_output {base : Word} (c : Invocation base) {s out : State}
    {obs : List InstructionObservation} {off : Nat}
    (ready : AtWrapper base c.cpu s off) (path : LinkedExecution base s obs out)
    (pc : out.pc = base+964#64) (stack : out.sp = s.sp) (live : out.status = .Running)
    (outside : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → out.mem.cells p = s.mem.cells p)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96).cells p) :
    CanReturn c out := by
  refine ⟨stack.trans ready.pointers.work,pc,live,fun image => path.keeps_code (ready.code image),?_⟩
  intro p inside
  exact (outside p (fun dst => c.stackOutput p ⟨saved_inside c p inside,dst⟩)).trans (saved p inside)

structure Emitted {base : Word} (c : Invocation base) (start out : State) (value : Nat × Nat × Nat) : Prop where
  ready : CanReturn c out
  value_eq : pointValue out.mem (layout c.cpu).destination = value
  outside : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → out.mem.cells p = start.mem.cells p

theorem emit_generic {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 884)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96).cells p) :
    let out := runDecoded (copyResult .sp 480 9) s
    ∃ events, Replay (Image.wrapper.program base) s (copyResult .sp 480 9) events out ∧
      LinkedExecution base s events out ∧ Emitted c s out (pointValue s.mem ((layout c.cpu).work+480#64)) := by
  dsimp only
  have effect := generic_copy s (generic_ready c ready)
  have live := effect.live.trans ready.live
  obtain ⟨ev,replay,path⟩ := replay_local local_sites.2.2.2.2.2.2.2.2.2.1 ready.pc ready.code live
  have pc : (runDecoded (copyResult .sp 480 9) s).pc = base + 964#64 := by
    rw [effect.pc,ready.pc,BitVec.add_assoc]
    rfl
  have frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p →
      (runDecoded (copyResult .sp 480 9) s).mem.cells p = s.mem.cells p := by
    intro p outside
    apply effect.outside p
    rwa [ready.pointers.dst]
  refine ⟨ev,replay,path,⟨can_return_of_output c ready path pc effect.stack live frame saved, ?_,frame⟩⟩
  rw [effect.memory,ready.pointers.dst,ready.pointers.work]
  exact copied_point s.mem _ _

open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)

def montgomeryOne : Nat := 2^384 % modulus

private theorem montgomery_one_encoding :
    fromFp (FieldOps.one : Fp) = montgomeryOne := by decide +kernel

private theorem montgomery_zero_encoding : fromFp (FieldOps.zero : Fp) = 0 := by decide +kernel

theorem affine_coordinates (l : Layout) (m : Arm64.Memory)
    (input : ∀ i, inputValue l m true i < modulus) :
    BlsG1Double.coordinates (decodeAffine (readAffine m l.second)) =
      (fieldValue m l.second, fieldValue m (l.second+48), montgomeryOne) := by
  have h := native_second l m input
  have x := congrFun h 0
  have y := congrFun h 1
  change fromFp (decodeAffine (readAffine m l.second)).x = fieldValue m (l.second+0#64) at x
  change fromFp (decodeAffine (readAffine m l.second)).y = fieldValue m (l.second+48#64) at y
  rw [BitVec.add_zero] at x
  exact Prod.ext x (Prod.ext y montgomery_one_encoding)

theorem infinity_coordinates :
    BlsG1Double.coordinates (G1.zero : G1 Fp) = (montgomeryOne,montgomeryOne,0) :=
  Prod.ext montgomery_one_encoding (Prod.ext montgomery_one_encoding montgomery_zero_encoding)

def emittedAffine (s : State) : State :=
  runDecoded (copyResult .x21 0 6 ++ writeOne 152 96 ++ [.b 776]) s

theorem emit_affine {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 96)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96).cells p)
    (one : fieldValue s.mem (onePool base).base = montgomeryOne) :
    ∃ events, Replay (Image.wrapper.program base) s (copyResult .x21 0 6 ++ writeOne 152 96 ++ [.b 776]) events (emittedAffine s) ∧
      LinkedExecution base s events (emittedAffine s) ∧ Emitted c s (emittedAffine s)
        (fieldValue s.mem (layout c.cpu).second,fieldValue s.mem ((layout c.cpu).second+48#64),montgomeryOne) := by
  let xy := runDecoded (copyResult .x21 0 6) s
  let final := runDecoded (writeOne 152 96) xy
  have first := affine_copy s (direct_affine_ready c ready)
  have firstMem : xy.mem = copyWords s.mem (layout c.cpu).destination (layout c.cpu).second 12 := by
    rw [first.memory,ready.pointers.dst,ready.pointers.second]
  have xyPc : xy.pc = base+BitVec.ofNat 64 152 := by
    rw [first.pc,ready.pc,BitVec.add_assoc]; rfl
  have savedDst := (decoded_register_frame keepsPointers (copyResult .x21 0 6) s (by decide +kernel)).regs 19 (by decide)
  have dst : xy.readReg64 .x19 = (layout c.cpu).destination := savedDst.trans ready.pointers.dst
  have secondReady : CopyReady xy (onePool base).base (xy.readReg64 .x19+96#64) 3 := by
    rw [dst]
    exact output_word_slice c
      (fun p read => by rw [firstMem]; exact writeWords_canRead _ _ _ _ _ _ (ready.context.readable _ _ read))
      (fun p write => by
        rw [firstMem,copyWords,Crypto.HMACSHA256.ARM64.writeWords_canWrite]
        exact ready.context.writable _ _ write) 96 (by decide)
  have last := write_one xy base 152 96 xyPc secondReady
  have lastMem : final.mem = copyWords xy.mem ((layout c.cpu).destination+96#64) (onePool base).base 6 := by
    rw [last.memory,dst]; rfl
  have form : emittedAffine s = (final.setPC (final.pc+776#64)) := by
    unfold emittedAffine
    rw [run_append,run_append]
    rfl
  have lastPc : (emittedAffine s).pc = base+964#64 := by
    rw [form]
    change final.pc + 776#64 = _
    rw [last.pc,xyPc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have lastLive : (emittedAffine s).status = .Running := by
    rw [form]
    exact last.live.trans (first.live.trans ready.live)
  have stack : (emittedAffine s).sp = s.sp := by
    rw [form]
    exact last.stack.trans first.stack
  have prefixFrame (p : Word) (outside : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      xy.mem.cells p = s.mem.cells p := by
    apply first.outside p
    rw [ready.pointers.dst]
    exact fun hit => outside (prefix_subset (by decide : 12 ≤ 18) hit)
  have suffixFrame (p : Word) (outside : ¬(slice (pointRegion (layout c.cpu).destination) 96 48).Contains p) :
      final.mem.cells p = xy.mem.cells p := by
    apply last.outside p
    rw [dst]
    exact outside
  have frame (p : Word) (outside : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (emittedAffine s).mem.cells p = s.mem.cells p := by
    rw [form]
    exact (suffixFrame p (fun h => outside (slice_inside _ _ _ c.outputValid (by change _ ≤ 144; decide) (by decide) p h))).trans
      (prefixFrame p outside)
  have pool : fieldValue xy.mem (onePool base).base = montgomeryOne := by
    rw [← one]
    apply congrArg Words.value
    apply read_field_agree _ c.oneValid
    intro p inside
    exact prefixFrame p (fun h => c.outOne p ⟨h,inside⟩)
  have z : fieldValue final.mem ((layout c.cpu).destination+96#64) = montgomeryOne := by
    rw [lastMem]
    have copied := copied_field xy.mem ((layout c.cpu).destination+96#64) (onePool base).base 6 0 (by decide) (by decide)
    rw [show BitVec.ofNat 64 (48*0) = 0#64 from rfl,BitVec.add_zero,BitVec.add_zero] at copied
    exact copied.trans pool
  have firstX : fieldValue xy.mem (layout c.cpu).destination = fieldValue s.mem (layout c.cpu).second := by
    rw [firstMem]
    simpa only [show BitVec.ofNat 64 (48*0) = 0#64 from rfl,BitVec.add_zero] using
      copied_field s.mem (layout c.cpu).destination (layout c.cpu).second 12 0 (by decide) (by decide)
  have firstY : fieldValue xy.mem ((layout c.cpu).destination+48#64) = fieldValue s.mem ((layout c.cpu).second+48#64) := by
    rw [firstMem]
    exact copied_field s.mem (layout c.cpu).destination (layout c.cpu).second 12 1 (by decide) (by decide)
  have lastX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) suffixFrame
  have lastY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) suffixFrame
  simp only [show BitVec.ofNat 64 (48*(0 : Fin 3).val) = 0#64 from rfl,BitVec.add_zero] at lastX
  have value : pointValue (emittedAffine s).mem (layout c.cpu).destination =
      (fieldValue s.mem (layout c.cpu).second,fieldValue s.mem ((layout c.cpu).second+48#64),montgomeryOne) := by
    rw [form]
    exact Prod.ext (lastX.trans firstX) (Prod.ext (lastY.trans firstY) z)
  obtain ⟨ev,replay,path⟩ := replay_local local_sites.2.2.1 ready.pc ready.code lastLive
  exact ⟨ev,replay,path,⟨can_return_of_output c ready path lastPc stack lastLive frame saved,value,frame⟩⟩

end Crypto.BlsG1AddAffine.ARM64
