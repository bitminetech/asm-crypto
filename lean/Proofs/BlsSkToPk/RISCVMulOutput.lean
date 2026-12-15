import Proofs.BlsSkToPk.RISCVMulChild

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (ImageGrants images_public entryLiteral EntryLiteral
  EntryChildCode activeStack doubleAnchor addAnchor double_placement add_placement savedArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000



open Crypto.BlsG1Mul.Standard.RISCV64 (EntryOutput addBase)
open Crypto.BlsG1Add.Standard.RISCV64 (extent poolRegion oneRegion)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64 (Access)
def addition (s : CPU) : CPU := {s with pc := addBase s.pc}

theorem AtMul.out {s t : CPU} {e} (h : AtMul s t) (p : Replay (imagesAt s) s e t)
    (good : (layoutAt s).Good) (data : MulPools s)
    (code : ∀ r, (layoutAt s).area.Disjoint (extent (addition (anchor s)) r))
    (write : ∀ q, (layoutAt s).area.Contains q → s.mem.canWrite q 1 = true)
    (aligned : (t.reg 2#5).toNat % 16 = 0) : EntryOutput (addBase t.pc) t := by
  have fit : 2224+144 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have reg : pointRegion (t.reg 12#5) = (layoutAt s).part 2224 144 := by
    rw [pointRegion,h.result];exact (layoutAt s).result_eq.symm
  have v := reg.symm ▸ good.extent _ _ fit
  have inside (q) (x : (pointRegion (t.reg 12#5)).Contains q) :=
    good.inside _ _ fit q (reg ▸ x)
  have al : (t.reg 12#5).toNat % 8 = 0 := by
    rw [h.stack] at aligned
    rw [h.result,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((layoutAt s).low.toNat+176)%8 = 0
    omega
  have pc : (addition t).pc = (add (anchor s)).pc := congrArg addBase h.anchors.1
  refine ⟨v,al,?_,?_,?_,?_,?_,?_⟩
  · intro i n f
    have hw := caller_region_write t.mem _ v (fun q x => keep_write p q (write q (inside q x))) i 8 f
    have hn : (t.reg 12#5 + BitVec.ofNat 64 i).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
        al, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),n]
    simpa only [pointRegion, Access.permitted, Crypto.RISCV64.Width.bytes, hn, decide_true, Bool.true_and] using hw
  · rw [reg,h.stack_eq];exact good.separate 0 2048 _ _ (by decide) fit
  · rw [entryLiteral,h.anchors.1]
    exact fun q x => data.infinity q ⟨inside q x.1,x.2⟩
  · intro op
    have eq : poolRegion (addition t) op = poolRegion (add (anchor s)) op := by
      cases op <;> simp only [poolRegion,pc]
    change (pointRegion _).Disjoint (poolRegion (addition t) op)
    rw [eq]
    exact fun q x => data.addAway op q ⟨inside q x.1,x.2⟩
  · change (pointRegion _).Disjoint (oneRegion (addition t))
    rw [oneRegion,pc]
    exact fun q x => data.oneAway q ⟨inside q x.1,x.2⟩
  · intro r
    have eq : extent (addition t) r = extent (addition (anchor s)) r := by
      have same : (addition t).pc = (addition (anchor s)).pc := pc
      cases r <;> simp only [extent,BlsG1Add.Standard.RISCV64.Image.addr,same]
    change (pointRegion _).Disjoint (extent (addition t) r)
    rw [eq]
    exact fun q x => code r q ⟨inside q x.1,x.2⟩

end Crypto.BlsSkToPk.RISCV64
