import Proofs.BlsSkToPk.X86MulResult

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace copy_one_grants copy_one_public)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000


open Crypto.X86_64 (byteView)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)

def compressEntry (base : Val) (x : Cpu) := Child.compress.entered base (execute compressArgs x)
def compressTrace (x : Cpu) := parentTrace compressArgs x ++ Child.compress.events (execute compressArgs x)

structure AtCompress (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = compressBase base
  link : t.mem.readSize .q (t.regs.get .rsp) = base+328#64
  stack : t.regs.get .rsp = (layoutAt s).low-8#64
  live : t.ms = none
  output : t.regs.get .rsi = s.regs.get .rsi
  input : t.regs.get .rdi = (layoutAt s).low+176#64
  value : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.read p = s.mem.read p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.read p = (launch base s).mem.read p

variable {base : Val} {s t x y : Cpu} {a : Authority}

theorem to_compress (r : Prefix base a s) (h : Multiplied base s x)
    (code : loaded instructions base x) (canonicalTarget : canonical (compressBase base) = true) :
    Both base a x (compressTrace x) (compressEntry base x) ∧ AtCompress base s (compressEntry base x) := by
  have g := r.parser.space
  obtain ⟨_,_,_,_,_,_,_,_,_,args,_,_,_⟩ := fragments
  obtain ⟨i,o,m,l,k,v⟩ := compressArgs_effect x h.live
  have fst := fragment_replay args h.pc code r.rights (compressArgs_grants _ _) v
  have pc : (execute compressArgs x).rip = base+BitVec.ofNat 64 Child.compress.site := by
    rw [k,h.pc,BitVec.add_assoc];rfl
  have tail := Child.compress.replay pc v canonicalTarget
    (fst.keeps_code ⟨r.rights.code,r.rights.separate⟩ code) r.rights
    (by rw [l,h.stack];exact slot_write g r.parser.stackWrite)
  obtain ⟨pos,sp,d,f,_,_,mem,live⟩ := Child.compress.effect base (execute compressArgs x)
  rw [m,l,h.stack] at mem
  rw [l,h.stack] at sp
  have inp := d.trans (i.trans (congrArg (fun z => z+176#64) h.stack))
  change (compressEntry base x).regs.get .rdi = _ at inp
  have fit : 2216+48 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have slot : (linkSlot s).Valid := g.extent 1880 8 (by change _ ≤ 2264;decide)
  have keep (p : Val) (away : ¬(linkSlot s).Contains p) : (compressEntry base x).mem.read p = x.mem.read p := by
    have delta := Crypto.ARM64.Imported.caller_outside_delta _ slot p away
    rw [link_eq] at delta
    unfold compressEntry
    rw [mem,Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ delta]
  refine ⟨Both.main (fst.append tail),pos,?_,sp,live.trans v,f.trans (o.trans h.output),inp,?_,?_,?_⟩
  · unfold compressEntry
    rw [mem,sp,readSize_writeSize_q];rfl
  · rw [inp]
    have ft : 2064+144 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
    have eq : pointRegion ((layoutAt s).low+176#64) = (layoutAt s).result := (layoutAt s).result_eq.symm
    refine (Crypto.BlsG1Add.Standard.X86_64.point_agrees _ (byteView x.mem) _ ?_ ?_).trans h.value
    · rw [eq];exact g.extent _ _ ft
    · intro p hit
      rw [eq] at hit
      have a := keep p (fun z => g.separate 1880 8 _ _ (by decide) ft p ⟨z,hit⟩)
      simp only [byteView,Arm64.Memory.ofFn,a]
  · exact fun p away => (keep p (fun z => away (g.inside 1880 8 (by change _ ≤ 2264;decide) p z))).trans (h.frame p away)
  · exact fun p hit => (keep p (fun z => g.separate 1880 8 _ _ (by decide) fit p ⟨z,hit⟩)).trans (h.saved p hit)

theorem compress_public (h : Multiplied base s x) (k : Multiplied base t y)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : compressTrace x = compressTrace y := by
  have low : layoutAt s = layoutAt t := by rw [layoutAt,layoutAt,sp]
  obtain ⟨_,_,_,l,m,_⟩ := compressArgs_effect x h.live
  obtain ⟨_,_,_,u,v,_⟩ := compressArgs_effect y k.live
  rw [compressTrace,compressTrace,compressArgs_public h.live k.live (h.pc.trans k.pc.symm),
    Child.events,Child.events,l,u,m,v,h.pc,k.pc,h.stack,k.stack,low]

end Crypto.BlsSkToPk.X86_64
