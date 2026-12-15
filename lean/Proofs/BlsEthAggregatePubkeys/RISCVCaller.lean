import Proofs.BlsEthAggregatePubkeys.RISCVToCompress

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsG1Compress.RISCV64 (SkData codeMember constantsMember sk_address sk_constants sk_stable Caller)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

variable {s : Session} {t : Position}

theorem AtCompress.image (h : AtCompress s t) : SkData (compressBase s.cpu.pc) t.cpu := by
  let b := compressBase s.cpu.pc
  have d := s.res.compression
  have same (p : Addr) (hit : compressStatic s.cpu p) : t.cpu.mem.cells p = s.cpu.mem.cells p :=
    h.active.static p (.inl (.inr hit))
  have keep (p) (hit : constantsMember b s.cpu p) := same p (.inr hit)
  have cells (i : BlsG1Compress.RISCV64.Image) (j) (lt : j < byteLength i.bytes+2) :
      t.cpu.mem.cells (i.address b s.cpu+BitVec.ofNat 64 j) = s.cpu.mem.cells (i.address b s.cpu+BitVec.ofNat 64 j) :=
    same _ (.inl ⟨i,caller_region_contains_offset _ (d.validCode i) j lt⟩)
  refine ⟨?_,?_,?_,?_,?_,sk_stable d.affineConstants keep,d.signWindow,?_,?_⟩
  · intro i
    rw [BlsG1Compress.RISCV64.codeArea,sk_address _ s.cpu t.cpu i]
    exact d.validCode i
  · intro i
    rw [sk_address _ s.cpu t.cpu i]
    intro j lt
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells i j (by omega)))).trans (d.loaded i j lt)
  · intro i
    rw [sk_address _ s.cpu t.cpu i]
    have x := d.placement i
    exact ⟨x.window,(canExec_cells_eq _ _ _ _ (cells i)).trans x.executable,x.packed⟩
  · intro i
    rw [sk_address _ s.cpu t.cpu i];exact d.codeAligned i
  · intro p hit
    rw [sk_constants _ s.cpu t.cpu p] at hit
    exact (h.active.grants p (.inl (.inl (.inr (.inr hit))))).2 (d.readConstants p hit)
  · exact (words_of_same_cells _ d.signWindow.extent (by decide : 48 ≤ 56)
      (fun p z => keep p (.inr (.inr z)))).trans d.signModulus
  · exact (word_of_same_cells _ d.signWindow.extent 48 (by decide : 48+8 ≤ 56)
      (fun p z => keep p (.inr (.inr z)))).trans d.signInverse

theorem AtCompress.protected (h : AtCompress s t) (p : Addr)
    (hit : (BlsG1Compress.RISCV64.scope (compressBase s.cpu.pc) t.cpu).protected p) :
    (sc s.cpu).protected p := by
  rcases hit with ((⟨i,x⟩|x|x)|(x|x))
  · rw [BlsG1Compress.RISCV64.codeArea,sk_address _ s.cpu t.cpu i] at x
    exact .inl (.inl (.inr (.inl ⟨i,x⟩)))
  · rw [sk_constants _ s.cpu t.cpu p] at x
    exact .inl (.inl (.inr (.inr x)))
  · rw [h.parts.2.1] at x
    exact .inr (.inl (s.res.good.inside 3264 144 (by change _ ≤ 3520;decide) p x))
  · rw [h.parts.2.2] at x;exact .inr (.inr x)
  · rw [h.parts.1] at x
    exact .inr (.inl (s.res.good.inside 1664 1600 (by change _ ≤ 3520;decide) p x))

theorem AtCompress.exclusive (h : AtCompress s t) (p : Addr)
    (hit : (BlsG1Compress.RISCV64.scope (compressBase s.cpu.pc) t.cpu).exclusive p) :
    (sc s.cpu).exclusive p := by
  rcases hit with x|x
  · rw [h.parts.2.2] at x;exact .inr x
  · rw [h.parts.1] at x
    exact .inl (s.res.good.inside 1664 1600 (by change _ ≤ 3520;decide) p x)

def compressionCaller (h : AtCompress s t) : Caller (compressBase s.cpu.pc) := by
  have r := s.res
  have k := h.image
  have ft : 1664+1600 ≤ (layoutAt s.cpu).bytes := by change _ ≤ 3520;decide
  have pt : 3264+144 ≤ (layoutAt s.cpu).bytes := by change _ ≤ 3520;decide
  have room : 3520 ≤ (s.cpu.reg 2#5).toNat := r.good.room
  have low : (layoutAt s.cpu).low.toNat % 16 = 0 ∧ 3264 ≤ (layoutAt s.cpu).low.toNat := by
    have al := r.stackAlign
    change (s.cpu.reg 2#5 - 256#64).toNat % 16 = 0 ∧ 3264 ≤ (s.cpu.reg 2#5 - 256#64).toNat
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.cpu.reg 2#5).toNat-256)%16 = 0 ∧ 3264 ≤ (s.cpu.reg 2#5).toNat-256
    omega
  have read (p) (x : (layoutAt s.cpu).area.Contains p) :=
    (h.active.grants p (.inr (.inl x))).2 (r.readStack p x)
  have write (p) (x : (layoutAt s.cpu).area.Contains p) :=
    (h.active.grants p (.inr (.inl x))).1.trans (r.writeStack p x)
  refine {
    cpu := t.cpu,atEntry := h.pc,alignedReturn := ?_,alignedStack := by rw [h.stack];exact low.1
    stackAvailable := by rw [h.stack];omega
    stackRAM := by rw [h.parts.1];exact r.stackRAM
    inputWindow := ?_,outputWindow := by rw [h.parts.2.2];exact r.out
    disjoint := ?_,stackInput := ?_,stackOutput := ?_
    noCodeWrite := ?_,noConstantWrite := ?_,validCode := k.validCode
    loaded := k.loaded,placement := k.placement,codeAligned := k.codeAligned
    readInput := by rw [h.parts.2.1];exact fun p x => read p (r.good.inside _ _ pt p x)
    readOutput := by rw [h.parts.2.2];exact fun p x => (h.active.grants p (.inr (.inr x))).2 (r.readOutput p x)
    writeOutput := by rw [h.parts.2.2];exact fun p x => (h.active.grants p (.inr (.inr x))).1.trans (r.writeOutput p x)
    readFrame := by rw [h.parts.1];exact fun p x => read p (r.good.inside _ _ ft p x)
    writeFrame := by rw [h.parts.1];exact fun p x => write p (r.good.inside _ _ ft p x)
    readConstants := k.readConstants
    canonical := h.valid
    affineConstants := k.affineConstants,signWindow := k.signWindow,signModulus := k.signModulus,signInverse := k.signInverse }
  · rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have x := r.aligned
    change (s.cpu.pc.toNat+46)%2 = 0
    omega
  · refine ⟨by rw [h.parts.2.1];exact r.good.extent _ _ pt,?_,by rw [BlsG1Compress.RISCV64.input,h.input];exact r.resultRAM⟩
    change (t.cpu.reg 10#5).toNat % 8 = 0
    rw [h.input]
    omega
  · rw [h.parts.2.1,h.parts.2.2]
    exact fun p x => r.noAlias p ⟨x.2,r.good.inside _ _ pt p x.1⟩
  · rw [h.parts.1,h.parts.2.1];exact r.good.separate 1664 1600 _ _ (by decide) pt
  · rw [h.parts.1,h.parts.2.2]
    exact fun p x => r.noAlias p ⟨x.2,r.good.inside _ _ ft p x.1⟩
  · rintro p hit ⟨i,z⟩
    rw [BlsG1Compress.RISCV64.codeArea,sk_address _ s.cpu t.cpu i] at z
    exact r.separated p (h.exclusive p hit) (.inl (.inr (.inl ⟨i,z⟩)))
  · intro p hit z
    rw [sk_constants _ s.cpu t.cpu p] at z
    exact r.separated p (h.exclusive p hit) (.inl (.inr (.inr z)))

end Crypto.BlsEthAggregatePubkeys.RISCV64
