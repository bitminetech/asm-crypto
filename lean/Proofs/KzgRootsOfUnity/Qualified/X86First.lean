import Proofs.KzgRootsOfUnity.Qualified.X86Power
import Proofs.KzgFrPow.X86Public
import Proofs.KzgFrPow.X86MemoryBridge

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue oneWords one_words_value)
open Crypto.Kzg.FrPow.X86_64 (copyOne copy_one_grants inserted_live
  inserted_pc inserted_regs initialized_words copy32_value copy32_frame block_agrees region_data)
open Crypto.Kzg.FrInverse.X86_64 (insertedLiteral)
open Crypto.HMACSHA256.ARM64 (writeWords)

private theorem copies_one_effect (s : Cpu) (alive : s.ms = none) :
    execute copyOne s = insertedLiteral s :=
  Crypto.Kzg.FrInverse.X86_64.copies_one_effect s alive

def firstCursors : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofNat 64 (x86OneOffset - 0x76 - 7)}, 7⟩,
   ⟨.lea .q .rdx {base := some .rbx}, 3⟩]

def firstIndex : Instr := ⟨.mov .d (.reg .r12) (.imm 1), 6⟩

private theorem first_cursors {base : Val} {s : Cpu} (pc : s.rip = base + 0x76#64) (live : s.ms = none) :
    execute firstCursors s =
      { s with
        regs := (s.regs.set .rcx (tableOnePool base).base).set .rdx (s.regs.get .rbx)
        rip := s.rip + 10#64 } := by
  simp only [firstCursors, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  rw [step_lea _ .rdx _ (by exact live) rfl]
  have delta : s.rip + 7#64 + BitVec.ofNat 64 (x86OneOffset - 0x76 - 7) = (tableOnePool base).base := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp (config := {decide := true}) [Ea.addr, Ea.offset, Value.writeView_q, delta, BitVec.add_assoc]

private theorem set_index (s : Cpu) (live : s.ms = none) :
    step firstIndex s = { s with regs := s.regs.set .r12 1#64, rip := s.rip + 6#64 } := by
  simp (config := {decide := true}) [firstIndex, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]
  rfl

structure FirstValue {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order) (first out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 130 + Crypto.Kzg.FrFromU64.X86_64.stepBound +
    Crypto.Kzg.FrPow.X86_64.stepBound ∧ LinkedReplay base c.authority s events out
  pc : out.rip = base + 0xa4#64
  stack : out.regs.get .rsp = locals s
  table : out.regs.get .rbx = s.regs.get .rsi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  index : out.regs.get .r12 = 1#64
  value : (readLimbs out.mem (locals s + 32#64)).value = encodeValue (root order)
  live : out.ms = none
  written : Prefix (byteView out.mem) (s.regs.get .rsi) order 1
  frame : ∀ p, ¬(element (s.regs.get .rsi) 0).Contains p → (byteView out.mem).cells p = (byteView first.mem).cells p

attribute [local irreducible] insertedLiteral

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem first_value_segment {base : Val} {s firstPower t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    {events : List Event} (budget : events.length ≤ 110 + Crypto.Kzg.FrFromU64.X86_64.stepBound +
      Crypto.Kzg.FrPow.X86_64.stepBound) (before : LinkedReplay base c.authority s events t)
    (rootValue : Powered base c.authority s firstPower t order) (two : 2 ≤ order) : ∃ out, FirstValue c t out ∧ LinkedReplay base c.authority t (publicEvents firstWord t) out := by
  let a := execute firstCursors t
  let b := insertedLiteral a
  let out := step firstIndex b
  have cursors := first_cursors rootValue.pc rootValue.live
  have src : a.regs.get .rcx = (tableOnePool base).base := by
    dsimp only [a]
    rw [cursors]
    simp
  have dst : a.regs.get .rdx = s.regs.get .rsi := by
    dsimp only [a]
    rw [cursors]
    simpa using rootValue.table
  have alive : a.ms = none := by dsimp only [a]; rw [cursors]; exact rootValue.live
  have bLive : b.ms = none := (inserted_live a).trans alive
  have beforeMem : a.mem = t.mem := by dsimp only [a]; rw [cursors]
  let point := element (s.regs.get .rsi) 0
  have pointEq : point = ⟨a.regs.get .rdx, 32⟩ := by
    unfold point element Crypto.HMACSHA256.regionSlice outputRegion
    simp [dst]
  have pointValid : point.Valid := element_valid c.tableValid (show 0 < order by omega)
  have sourceMem : tableOnePool base ∈ fixedRegions base s := by simp [fixedRegions]
  have sourceValid := c.fixedValid _ sourceMem
  have destWrite : ∀ p, point.Contains p → canonical p = true ∧ c.authority.writable p :=
    fun p hit => c.writable p (.inr (element_contains (i := 0) c.tableValid (by omega) hit))
  have oneData := copy_one_grants a alive (fun off fits => by
    change Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨false, a.regs.get .rcx + BitVec.ofNat 64 off, 8⟩
    rw [src]
    exact region_data _ _ sourceValid false (c.fixed_read sourceMem) off 8 (by exact fits))
    (fun off fits => by
      change Crypto.Kzg.FrMul.X86_64.DataPermitted c.authority ⟨true, a.regs.get .rdx + BitVec.ofNat 64 off, 8⟩
      have addr : point.base = a.regs.get .rdx := congrArg Region.base pointEq
      rw [← addr]
      exact region_data c.authority point pointValid true destWrite off 8 (by exact fits))
  have codeEq : firstWord = firstCursors ++ copyOne ++ [firstIndex] := rfl
  have data : DataGrants c.authority firstWord t := by
    rw [codeEq, data_grants_append, data_grants_append]
    refine ⟨⟨?_, regular_grants oneData⟩, ?_⟩
    · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  have output : execute firstWord t = out := by
    rw [codeEq, Crypto.Poly1305.X86_64.execute_append, Crypto.Poly1305.X86_64.execute_append, copies_one_effect _ alive]
    rfl
  have outState := set_index b bLive
  have finalLive : out.ms = none := by dsimp only [out]; rw [outState]; exact bLive
  have first_fragment : Wrapper.roots.checkFragment 0x76 firstWord = true := by decide +kernel
  have path := fragment_replay first_fragment rootValue.pc
    (before.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) data (output.symm ▸ finalLive)
  rw [output] at path
  have aRegs (r : GPR) (rcx : GPR.rcx ≠ r) (rdx : GPR.rdx ≠ r) : a.regs.get r = t.regs.get r := by
    dsimp only [a]
    rw [cursors, Regs.get_set_ne _ _ _ _ rdx, Regs.get_set_ne _ _ _ _ rcx]
  have outReg (r : GPR) (keep : r ≠ .r12 ∧ r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx) :
      out.regs.get r = t.regs.get r := by
    dsimp only [out]
    rw [outState, Regs.get_set_ne _ _ _ _ keep.1.symm]
    exact (inserted_regs _ _ keep.2.1.symm).trans (aRegs _ keep.2.2.1.symm keep.2.2.2.symm)
  have memory : byteView out.mem = writeWords (byteView t.mem) (s.regs.get .rsi)
      (fun i => (byteView t.mem).read64 ((tableOnePool base).base + BitVec.ofNat 64 (8 * i))) 4 := by
    have copied := initialized_words a (by rw [src]; exact sourceValid)
      (by rw [pointEq] at pointValid; exact pointValid)
      (by
        have d := c.tableFixed _ sourceMem
        intro p h
        have atDest : point.Contains p := by rw [pointEq]; exact h.2
        have atSource : (tableOnePool base).Contains p := by
          change (⟨(tableOnePool base).base, 32⟩ : Region).Contains p
          rw [← src]
          exact h.1
        exact d p ⟨element_contains (i := 0) c.tableValid (by omega) atDest, atSource⟩)
    dsimp only [out]
    rw [outState]
    change byteView b.mem = _
    rw [copied, beforeMem, src, dst]
  have unchanged := copy32_frame pointValid (by change point.bytes = 32; rfl)
    (m := t.mem) (n := out.mem) (src := (tableOnePool base).base)
    (by simpa [point, element, outputRegion, Crypto.HMACSHA256.regionSlice] using memory)
  have value : readLimbs out.mem (s.regs.get .rsi) = oneWords := by
    rw [copy32_value memory, c.fixed_limbs before sourceMem (by change 32 ≤ 32; decide)]
    exact c.oneBytes
  refine ⟨out, ⟨⟨_, by simp only [List.length_append, public_length]; have len : firstWord.length ≤ 20 := (by decide); omega, before.append path⟩, ?_, (outReg _ (by decide)).trans rootValue.sp,
    (outReg _ (by decide)).trans rootValue.table, (outReg _ (by decide)).trans rootValue.orderReg, ?_, ?_, finalLive, ?_, unchanged⟩, path⟩
  · dsimp only [out]
    rw [outState, inserted_pc]
    change a.rip + 30#64 + 6#64 = _
    have aPc : a.rip = t.rip + 10#64 := by dsimp only [a]; rw [cursors]
    rw [aPc, rootValue.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · dsimp only [out]
    rw [outState]
    simp
  · let area : Region := ⟨locals s + 32#64, 32⟩
    have areaPlace : area = Crypto.HMACSHA256.regionSlice (stackArea s) 240 32 := point_slice s
    have areaValid : area.Valid := by
      rw [areaPlace]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide)
    have same := block_agrees area areaValid (by change 32 ≤ 32; decide) (m := out.mem) (n := t.mem)
      (fun p has => unchanged p (fun hit => c.stackTable p ⟨
        Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide) p
          (show (Crypto.HMACSHA256.regionSlice (stackArea s) 240 32).Contains p by rwa [← areaPlace]),
        element_contains (i := 0) c.tableValid (by omega) hit⟩))
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans rootValue.value
  · exact prefix_one (congrArg Crypto.P256.ModAdd.Words.value value |>.trans one_words_value)

theorem first_value {base : Val} {s firstPower t : Cpu} {order : Nat} (c : ScopedInvocation base s order)
    {events : List Event} (budget : events.length ≤ 110 + Crypto.Kzg.FrFromU64.X86_64.stepBound +
      Crypto.Kzg.FrPow.X86_64.stepBound) (before : LinkedReplay base c.authority s events t)
    (rootValue : Powered base c.authority s firstPower t order) (two : 2 ≤ order) : ∃ out, FirstValue c t out := by
  obtain ⟨u, done, _⟩ := first_value_segment c budget before rootValue two
  exact ⟨u, done⟩

theorem first_events_public {base : Val} {s t : Cpu} (pcS : s.rip = base + 0x76#64)
    (pcT : t.rip = base + 0x76#64) (ls : s.ms = none) (lt : t.ms = none)
    (pointer : s.regs.get .rbx = t.regs.get .rbx) :
    publicEvents firstWord s = publicEvents firstWord t := by
  let a := execute firstCursors s
  let b := execute firstCursors t
  have ea := first_cursors pcS ls
  have eb := first_cursors pcT lt
  have liveA : a.ms = none := by dsimp only [a]; rw [ea]; exact ls
  have liveB : b.ms = none := by dsimp only [b]; rw [eb]; exact lt
  have here : a.rip = b.rip := by
    change (execute firstCursors s).rip = (execute firstCursors t).rip
    rw [ea, eb]
    exact congrArg (· + 10#64) (pcS.trans pcT.symm)
  have source : a.regs.get .rcx = b.regs.get .rcx := by
    change (execute firstCursors s).regs.get .rcx = (execute firstCursors t).regs.get .rcx
    rw [ea, eb]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have dest : a.regs.get .rdx = b.regs.get .rdx := by
    change (execute firstCursors s).regs.get .rdx = (execute firstCursors t).regs.get .rdx
    rw [ea, eb]
    simpa using pointer
  have cursors : publicEvents firstCursors s = publicEvents firstCursors t := by
    apply pure_observe _ (by decide) (pcS.trans pcT.symm) liveA liveB
    intro i used u
    simp only [firstCursors, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> rfl
  have copied : publicEvents copyOne a = publicEvents copyOne b := by
    rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
    exact Crypto.Kzg.FrPow.X86_64.copy_one_public liveA liveB here source dest
  have last (p q : Cpu) (pc : p.rip = q.rip) :
      publicEvents [firstIndex] p = publicEvents [firstIndex] q := by
    change [(p.rip, firstIndex, ([] : List Crypto.ARM64.Imported.DataAccess))] = [(q.rip, firstIndex, [])]
    rw [pc]
  rw [show firstWord = firstCursors ++ (copyOne ++ [firstIndex]) from rfl]
  simp only [publicEvents_append, cursors]
  change publicEvents firstCursors t ++ (publicEvents copyOne a ++ _) =
    publicEvents firstCursors t ++ (publicEvents copyOne b ++ _)
  have pos : (execute copyOne a).rip = (execute copyOne b).rip := by
    rw [copies_one_effect _ liveA, copies_one_effect _ liveB, inserted_pc, inserted_pc, here]
  rw [copied, last _ _ pos]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
