import Proofs.BlsG2Compress.X86AfterSign
import Proofs.BlsG2Compress.X86Tail
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpNeg (ofLE_words)

private theorem head_memory (s : Cpu) (live : s.ms = none) : (headEnd s).mem = (captured s).mem := by
  have cap := capture_effect s live
  have fold := scan_effect (captured s) cap.live
  have flag := mark_effect (scanned (captured s)) fold.live
  have shape : headEnd s = marked (scanned (captured s)) := by
    simp [headEnd,head,Crypto.Poly1305.X86_64.execute_append,captured,scanned,marked]
  rw [shape,flag.memory,fold.memory]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem head_mask {base : Val} (c : Invocation base) : (headEnd c.cpu).regs.get .r12 =
    if (Crypto.BlsG2Affine.decode (point c.cpu)).isInfinity then 192#64 else 128#64 := by
  obtain ⟨seen, run, exactSeen⟩ := prefix_replay c
  have ctx := keeps_readonly c run
  have low := input_limbs c ctx 192 (by decide)
  have high := input_limbs c ctx 240 (by decide)
  rw [head_memory _ c.live] at low high
  have address : (input c.cpu).base + 192#64 + 48#64 = (input c.cpu).base + 240#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [(head_effect c).2,zMask,address,low,high]
  apply if_congr ?_ rfl rfl
  rw [BitVec.or_eq_zero_iff,← address]
  simp only [infinity_agrees _ c.canonical,decide_eq_true_eq]
  have z0 : (point c.cpu).z.c0 = (readLimbs c.cpu.mem ((input c.cpu).base + 192#64)).bytes := by
    rw [Crypto.BlsFp2Inverse.X86_64.limbs_view]
    rfl
  have z1 : (point c.cpu).z.c1 = (readLimbs c.cpu.mem ((input c.cpu).base + 192#64 + 48#64)).bytes := by
    rw [Crypto.BlsFp2Inverse.X86_64.limbs_view]
    rfl
  rw [z0,z1]
  exact and_congr
    (Crypto.BlsFp2SignBit.zero_reduce (readLimbs c.cpu.mem ((input c.cpu).base + 192#64)))
    (Crypto.BlsFp2SignBit.zero_reduce (readLimbs c.cpu.mem ((input c.cpu).base + 192#64 + 48#64)))

structure BodyResult {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  cursor : Cursor base c.cpu s 191
  mask : s.regs.get .r12 = if (Crypto.BlsG2Affine.decode (point c.cpu)).isInfinity then 192#64 else 128#64
  sign : s.mem.readSize .q (signArea c.cpu).base = signOf c.cpu
  high : (readLimbs s.mem (Coefficient.high.destination c.cpu).base).bytes.toList = Coefficient.high.encoding c.cpu
  low : (readLimbs s.mem (Coefficient.low.destination c.cpu).base).bytes.toList = Coefficient.low.encoding c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p
  context : Context c s

private theorem keeps_high {base : Val} {c : Invocation base} {s t : Cpu} (stage : AfterBytes c .low s t) :
    readLimbs t.mem (Coefficient.high.destination c.cpu).base =
      readLimbs s.mem (Coefficient.high.destination c.cpu).base := by
  apply limbs_agree _ (regionSlice_valid _ 0 48 c.validOutput (by decide : 0+48 ≤ 96))
  intro p held
  apply stage.unchanged p
  · intro h
    exact c.stackOutput p ⟨regionSlice_inside _ 1232 288 (frame_valid c) (by decide : 1232+288 ≤ 1784) p h,
      Coefficient.high.destination_inside c p held⟩
  · intro h
    exact regionSlices_disjoint _ 0 48 48 48 c.validOutput (by decide) (by decide : 48+48 ≤ 96) p ⟨held,h⟩

private theorem sign_keeps_bytes {base : Val} {c : Invocation base} {s t : Cpu} (stage : AfterSign c s t)
    (i : Coefficient) : readLimbs t.mem (i.destination c.cpu).base = readLimbs s.mem (i.destination c.cpu).base := by
  apply limbs_agree _ (regionSlice_valid _ _ _ c.validOutput i.output_bound)
  intro p held
  have out := i.destination_inside c p held
  exact stage.unchanged p (fun h => c.stackOutput p
    ⟨regionSlice_inside _ 1168 352 (frame_valid c) (by decide : 1168+352 ≤ 1784) p h,out⟩)
    (fun h => c.stackOutput p ⟨regionSlice_inside _ 1712 8 (frame_valid c) (by decide : 1712+8 ≤ 1784) p h,out⟩)

private theorem saved_before_emit {base : Val} (c : Invocation base) {a high low s : Cpu}
    (aff : AfterAffine c a) (hi : AfterBytes c .high a high) (lo : AfterBytes c .low high low) (sign : AfterSign c low s)
    (p : Val) (inside : (savedArea c.cpu).Contains p) : s.mem.read p = (pushedMemory c.cpu 6).read p := by
  have extent : 1736+48 ≤ 1784 := by decide
  have kept (offset count : Nat) (fits : offset+count ≤ 1736) :
      ¬(regionSlice (frame c.cpu) offset count).Contains p :=
    fun h => regionSlices_disjoint _ _ _ 1736 48 (frame_valid c) fits extent p ⟨h,inside⟩
  have outside : ¬(output c.cpu).Contains p := fun h =>
    c.stackOutput p ⟨regionSlice_inside _ 1736 48 (frame_valid c) extent p inside,h⟩
  have before : (headEnd c.cpu).mem = pushedMemory c.cpu 6 :=
    (head_memory c.cpu c.live).trans (capture_effect c.cpu c.live).memory
  exact (sign.unchanged p (kept 1168 352 (by decide)) (kept 1712 8 (by decide))).trans
    ((lo.unchanged p (kept 1232 288 (by decide)) (fun h => outside (Coefficient.low.destination_inside c p h))).trans
      ((hi.unchanged p (kept 1232 288 (by decide)) (fun h => outside (Coefficient.high.destination_inside c p h))).trans
        ((aff.unchanged p (kept 0 1712 (by decide))).trans ((nested_link_unchanged c (child := .affine)
          (head_effect c).1 p (kept 1512 8 (by decide))).trans (congrArg (fun m : Mem => m.read p) before)))))

theorem body_result {base : Val} (c : Invocation base) {a h l s : Cpu} (aff : AfterAffine c a)
    (hi : AfterBytes c .high a h) (lo : AfterBytes c .low h l) (sign : AfterSign c l s) : BodyResult c s := by
  refine ⟨sign.cursor,sign.mask.trans (lo.mask.trans (hi.mask.trans (aff.mask.trans (head_mask c)))),
    sign.word,?_,?_,saved_before_emit c aff hi lo sign,sign.context⟩
  · rw [sign_keeps_bytes sign .high,keeps_high lo]
    exact hi.encoding
  · rw [sign_keeps_bytes sign .low]
    exact lo.encoding

set_option maxRecDepth 22000 in
set_option maxHeartbeats 7000000 in
theorem body_pair {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) {s t : Cpu}
    (firstA : AfterAffine a s) (firstB : AfterAffine b t) :
    ∃ outA outB trace, trace.length ≤ 9 + 2*Crypto.BlsFpToBytes.X86_64.StandardCall.stepBound + Crypto.BlsFp2SignBit.X86_64.StandardCall.stepBound ∧
      LinkedReplay (leaves base) a.authority s trace outA ∧ LinkedReplay (leaves base) b.authority t trace outB ∧
      BodyResult a outA ∧ BodyResult b outB := by
  have left := affine_encoding firstA
  have right := affine_encoding firstB
  have addr (origin : Cpu) : (Coefficient.high.source origin).base = (affineArea origin).base + 48#64 := by
    change (affineHigh origin).base = _
    rw [affine_high_eq,affine_area_eq]
  have hiA : (readLimbs s.mem (Coefficient.high.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [addr]
    simpa only [Crypto.BlsFpNeg.Valid,affineWords,readCoordinate,ofLE_words] using left.1.2
  have hiB : (readLimbs t.mem (Coefficient.high.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [addr]
    simpa only [Crypto.BlsFpNeg.Valid,affineWords,readCoordinate,ofLE_words] using right.1.2
  obtain ⟨u,v,first,limFirst,stepA,stepB,upperA,upperB⟩ :=
    bytes_pair .high a b same firstA.cursor firstB.cursor firstA.context firstB.context hiA hiB
      (by rw [addr]; exact left.2.2.1) (by rw [addr]; exact right.2.2.1)
  have keepA : readLimbs u.mem (Coefficient.low.source a.cpu).base = readLimbs s.mem (affineArea a.cpu).base :=
    upperA.keeps_field 1520 (by decide) (by decide)
  have keepB : readLimbs v.mem (Coefficient.low.source b.cpu).base = readLimbs t.mem (affineArea b.cpu).base :=
    upperB.keeps_field 1520 (by decide) (by decide)
  have loA : (readLimbs u.mem (Coefficient.low.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [keepA]
    simpa only [Crypto.BlsFpNeg.Valid,affineWords,readCoordinate,ofLE_words] using left.1.1
  have loB : (readLimbs v.mem (Coefficient.low.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [keepB]
    simpa only [Crypto.BlsFpNeg.Valid,affineWords,readCoordinate,ofLE_words] using right.1.1
  obtain ⟨x,y,last,limLast,bytesA,bytesB,lowerA,lowerB⟩ :=
    bytes_pair .low a b same upperA.cursor upperB.cursor upperA.context upperB.context loA loB
      (by rw [keepA]; exact left.2.2.2.1)
      (by rw [keepB]; exact right.2.2.2.1)
  have ya := lowerA.keeps_y.trans upperA.keeps_y
  have yb := lowerB.keeps_y.trans upperB.keeps_y
  obtain ⟨outA,outB,sign,limSign,runA,runB,retA,retB⟩ :=
    sign_pair a b same lowerA.cursor lowerB.cursor lowerA.context lowerB.context
      (by rw [ya]; exact left.2.1) (by rw [yb]; exact right.2.1)
      (by rw [ya]; exact left.2.2.2.2) (by rw [yb]; exact right.2.2.2.2)
  refine ⟨outA,outB,_,?_,(stepA.append bytesA).append runA,(stepB.append bytesB).append runB,
    body_result a firstA upperA lowerA retA,body_result b firstB upperB lowerB retB⟩
  simp only [List.length_append]
  omega

end Crypto.BlsG2Compress.X86_64
