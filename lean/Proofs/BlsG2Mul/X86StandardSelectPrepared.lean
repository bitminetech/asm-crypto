import Proofs.BlsG2Mul.X86StandardInspect

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double (pointValue pointRegion)
open Crypto.P256.ModMul.X86_64 (readLimbs)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem prepared_selection {base : Val} {auth : Authority} (s : Cpu) (i : Fin 256)
    (pc : s.rip = base + 654#64) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (scalarRead : ∀ p, DataByte ⟨false,scalarLimb s i,8⟩ p → canonical p = true ∧ auth.readable p)
    (selectorPC : canonical (base + 682#64) = true)
    (rights : SelectorRights auth s)
    (dstValid : (pointRegion (s.regs.get .rsp + 288#64)).Valid)
    (srcValid : (pointRegion (s.regs.get .rbp)).Valid)
    (apart : (pointRegion (s.regs.get .rsp + 288#64)).Disjoint (pointRegion (s.regs.get .rbp))) :
    ∃ out events, LinkedReplay (family base) auth s events out ∧
      out.rip = base + 725#64 ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      pointValue (byteView out.mem) (s.regs.get .rsp + 288#64) =
        pointValue (byteView s.mem)
          (if (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val
            then s.regs.get .rbp else s.regs.get .rsp + 288#64) := by
  let bit := (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val
  let mid := execute maskInstructions (execute inspect s)
  obtain ⟨path,prepared⟩ := prepare_bit_replay i pc live counter code authority scalarRead
  have midPC : mid.rip = base + 682#64 := by rw [prepared.pc,pc]; bv_omega
  have midCode := path.keeps_code ⟨authority.code,authority.separate⟩ code
  have midRights : SelectorRights auth mid := by
    refine ⟨?_,?_,?_⟩
    · intro k p; simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack] using rights.readPoint k p
    · intro k p; simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack] using rights.writePoint k p
    · intro k p; simpa only [show mid.regs.get .rbp = s.regs.get .rbp from prepared.point] using rights.readInput k p
  have dv : (pointRegion (mid.regs.get .rsp + 288#64)).Valid := by rw [prepared.stack]; exact dstValid
  have sv : (pointRegion (mid.regs.get .rbp)).Valid := by rw [prepared.point]; exact srcValid
  have ap : (pointRegion (mid.regs.get .rsp + 288#64)).Disjoint (pointRegion (mid.regs.get .rbp)) := by
    rw [prepared.stack,prepared.point]; exact apart
  have ⟨walk,done⟩ := selector_prefix mid bit prepared.live midPC prepared.cursor prepared.mask
    (midPC ▸ selectorPC) midCode authority midRights 36 (by decide)
  have mem := selector_prefix_memory mid bit prepared.live midPC prepared.cursor prepared.mask
    (midPC ▸ selectorPC) midCode authority midRights dv sv ap 36 (by decide)
  have value := selector_final_point mem
  refine ⟨selectPrefix mid 36,_,path.append walk,?_,done.live,
    done.stack.trans prepared.stack,done.input.trans prepared.point,?_⟩
  · rw [done.pc,midPC]
    simp only [show ¬36 < 36 by decide, if_false]
    bv_omega
  · simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack,
      show mid.regs.get .rbp = s.regs.get .rbp from prepared.point,
      show mid.mem = s.mem from prepared.memory, bit] using value

#print axioms prepared_selection
end Crypto.BlsG2Mul.Standard.X86_64
