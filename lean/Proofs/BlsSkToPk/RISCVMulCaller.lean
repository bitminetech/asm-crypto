import Proofs.BlsSkToPk.RISCVMulOutput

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

open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.BlsG1Mul.Standard.RISCV64 (EntryResources)

structure Prefix (s : CPU) : Prop where
  parser : ParserResources s
  rights : CodeGrants riscvInstructions s.pc s
  save : ∀ j : Fin 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val))
      .double).permitted s.mem = true
  pools : Pools s
  xy : WordGrants s (s.pc+25648#64) ((layoutAt s).low+32#64) 12
  z : WordGrants s (s.pc+25216#64) ((layoutAt s).low+128#64) 6
  stackRead : ∀ q, (layoutAt s).area.Contains q → s.mem.canRead q 1 = true
  mul : MulPools s
  code : ∀ r, (layoutAt s).area.Disjoint (extent (addition (anchor s)) r)
  execute : ImageGrants (anchor s) s

variable {s t : CPU} {e : List (List Access)}

theorem caller (r : Prefix s) (h : AtMul s t) (run : Replay (imagesAt s) s e t) :
    EntryResources t := by
  have g := r.parser.space
  obtain ⟨l,j⟩ := h.images run r.parser.code r.execute
  obtain ⟨st,i,al⟩ := mul_memory h g run r.stackRead r.parser.stackWrite r.parser.aligned
  refine ⟨l,j,st,al,?_,i,h.infinity run g r.mul,h.out run g r.mul r.code r.parser.stackWrite al,
    h.child run g r.mul l j⟩
  rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  have x := r.rights.align
  change (s.pc.toNat+122)%2 = 0
  omega

def prefixTrace (s : CPU) (e : List (List Access)) :=
  (e ++ [[Access.fetch (s.pc+40#64) 2]]) ++ mulTrace (decided s)

theorem prefix_run (r : Prefix s) (p : ParseRun s e) (ok : accepted (key s) = true) :
    Replay (imagesAt s) s (prefixTrace s e) (mulEntry s) ∧ AtMul s (mulEntry s) := by
  obtain ⟨g,h⟩ := gate_path p r.parser.code r.rights
  obtain ⟨q,k⟩ := mul_launch h ok r.parser.space r.pools (g.keeps_code r.parser.code)
    (rights_after g r.rights) (by rw [h.stack];exact r.xy.after g) (by rw [h.stack];exact r.z.after g)
  exact ⟨g.append q,k⟩

theorem prefix_public (r : Prefix s) (w : Prefix t) (p : ParseRun s e) (q : ParseRun t e)
    (ok : accepted (key s) = true) (ok' : accepted (key t) = true)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    prefixTrace s e = prefixTrace t e := by
  have a := (gate_path p r.parser.code r.rights).2
  have b := (gate_path q w.parser.code w.rights).2
  have start : Starts s (decided s) := ⟨by rw [a.pc,destination,ok];rfl,by
    rw [a.stack];exact r.parser.space.placement r.pools.xyValid r.pools.oneValid r.pools.gx r.pools.oz⟩
  have start' : Starts t (decided t) := ⟨by rw [b.pc,destination,ok'];rfl,by
    rw [b.stack];exact w.parser.space.placement w.pools.xyValid w.pools.oneValid w.pools.gx w.pools.oz⟩
  have ck := staging (launch_effect s.pc s rfl) r.parser.space r.pools a ok
  have dk := staging (launch_effect t.pc t rfl) w.parser.space w.pools b ok'
  have pos := ck.pc.trans ((congrArg (fun x => x+118#64) pc).trans dk.pc.symm)
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  rw [prefixTrace,prefixTrace,pc,mulTrace,mulTrace,prepare_public start start' pc (by rw [a.stack,b.stack,low]),
    call_public _ pos]

end Crypto.BlsSkToPk.RISCV64
