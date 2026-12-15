import Proofs.BlsSkToPk.RISCVMulResult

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


open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.BlsG1Mul.Standard.RISCV64 (ambient_entry_return_pair traceCount entryStack)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)


open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.RISCV64.Linked (fragment_replay)

def compressEntry (s : CPU) := Child.compress.entered (execute compressArgs s)
def compressTrace (s : CPU) := observations compressArgs s ++ Child.compress.events (execute compressArgs s)

structure AtCompress (s t : CPU) : Prop where
  pc : t.pc = compressBase s.pc
  link : t.reg 1#5 = s.pc+130#64
  stack : t.reg 2#5 = (layoutAt s).low
  output : t.reg 11#5 = s.reg 11#5
  input : t.reg 10#5 = (layoutAt s).low+176#64
  value : pointValue t.mem (t.reg 10#5) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.cells p = (launched s).mem.cells p

variable {s t x y : CPU}

theorem to_compress (r : Prefix s) (h : AtMul s (mulEntry s)) (v : Multiplied s x)
    {e} (run : Replay (imagesAt s) s e x) :
    Replay (imagesAt s) x (compressTrace x) (compressEntry x) ∧ AtCompress s (compressEntry x) := by
  have g := r.parser.space
  obtain ⟨_,_,_,_,_,_,_,_,_,args,_,_,_⟩ := fragments s
  have fst := fragment_replay args v.pc (run.keeps_code r.parser.code)
    (rights_after run r.rights) (compressArgs_events _).1
  obtain ⟨i,o,m,l,k⟩ := compressArgs_effect x
  have pc : (execute compressArgs x).pc = s.pc+BitVec.ofNat 64 Child.compress.site := by
    rw [k,v.pc,BitVec.add_assoc];rfl
  have tail := Child.compress.replay pc ((run.append fst).keeps_code r.parser.code)
    (rights_after (run.append fst) r.rights)
  obtain ⟨a,b,c,d,f,_,mem,_⟩ := Child.compress.effect _ _ pc
  have inp := d.trans (i.trans (congrArg (fun z => z+176#64) v.stack))
  have fit : 2368+112 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  refine ⟨fst.append tail,a,b,c.trans (l.trans v.stack),f.trans (o.trans v.output),inp,?_,?_,?_⟩
  · unfold compressEntry
    rw [inp,mem,m];exact v.value
  · intro p away
    unfold compressEntry
    rw [mem,m]
    exact (v.frame p (fun z => away (g.inside 0 2048 (by change _ ≤ 2480;decide) p z))
      (fun z => away (g.inside 2224 144 (by change _ ≤ 2480;decide) p z))).trans (h.outside g p away)
  · intro p hit
    unfold compressEntry
    rw [mem,m]
    exact (v.frame p (fun z => g.separate 0 2048 _ _ (by decide) fit p ⟨z,hit⟩)
      (fun z => g.separate 2224 144 _ _ (by decide) fit p ⟨z,hit⟩)).trans
      (h.memory.frame p (fun z => g.separate 2048 320 _ _ (by decide) fit p ⟨z,hit⟩))

theorem compress_public (h : Multiplied s x) (k : Multiplied t y) (pc : s.pc = t.pc) :
    compressTrace x = compressTrace y := by
  have pos : (execute compressArgs x).pc = (execute compressArgs y).pc := by
    rw [(compressArgs_effect _).2.2.2.2,(compressArgs_effect y).2.2.2.2,h.pc,k.pc,pc]
  rw [compressTrace,compressTrace,(compressArgs_events x).2,(compressArgs_events y).2,h.pc,k.pc,pc,
    call_public _ pos]

end Crypto.BlsSkToPk.RISCV64
