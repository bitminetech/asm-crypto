import Proofs.ARM64.SHAOutput

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256

private def initialAddress : Arm64.Instr := .adr false .x9 0x31c
private def initialLoad : Arm64.Instr := .simdLdSt1Multi true true 2 2 .x9 false 0 0
private def constantAddress : Arm64.Instr := .adr false .x4 0x214

private theorem pool_words : ∀ i : Fin 8, imageWords[232 + i.val]! = Spec.initial.words[i.val]! := by
  decide +kernel

private theorem initial_load_values (base : BitVec 64) (m : Arm64.Memory)
    (code : (program base).CodeLoaded m) :
    (m.readSimdSized .Q128 (base + 0x3a0), m.readSimdSized .Q128 (base + 0x3b0)) =
      pack Spec.initial.words := by
  have word (i : Fin 8) :
      m.read32 (base + BitVec.ofNat 64 (4 * (232 + i.val))) = Spec.initial.words[i.val]! :=
    (loaded_image_word base m code ⟨232 + i.val, by have := i.isLt; omega⟩).trans (pool_words i)
  have w0 : m.read32 (base + 0x3a0#64) = Spec.initial.words[0] := word ⟨0, by decide⟩
  have w1 : m.read32 (base + 0x3a4#64) = Spec.initial.words[1] := word ⟨1, by decide⟩
  have w2 : m.read32 (base + 0x3a8#64) = Spec.initial.words[2] := word ⟨2, by decide⟩
  have w3 : m.read32 (base + 0x3ac#64) = Spec.initial.words[3] := word ⟨3, by decide⟩
  have w4 : m.read32 (base + 0x3b0#64) = Spec.initial.words[4] := word ⟨4, by decide⟩
  have w5 : m.read32 (base + 0x3b4#64) = Spec.initial.words[5] := word ⟨5, by decide⟩
  have w6 : m.read32 (base + 0x3b8#64) = Spec.initial.words[6] := word ⟨6, by decide⟩
  have w7 : m.read32 (base + 0x3bc#64) = Spec.initial.words[7] := word ⟨7, by decide⟩
  change (m.readSimdSized .Q128 (base + 0x3a0#64), m.readSimdSized .Q128 (base + 0x3b0#64)) = _
  rw [read_quad_as_words, read_quad_as_words]
  simp only [BitVec.add_assoc, show 0x3a0#64 + 4 = 0x3a4#64 from rfl,
    show 0x3a0#64 + 8 = 0x3a8#64 from rfl, show 0x3a0#64 + 12 = 0x3ac#64 from rfl,
    show 0x3b0#64 + 4 = 0x3b4#64 from rfl, show 0x3b0#64 + 8 = 0x3b8#64 from rfl,
    show 0x3b0#64 + 12 = 0x3bc#64 from rfl, w0, w1, w2, w3, w4, w5, w6, w7, pack]

structure Initialized (base : BitVec 64) (s out : Arm64.State) : Prop where
  pc : out.pc = base + 0x90
  live : out.status = s.status
  mem : out.mem = s.mem
  stack : out.sp = s.sp
  key : out.readReg64 .x4 = base + 0x2a0
  gpr : ∀ r, r ≠ .x4 → r ≠ .x9 → out.readReg64 r = s.readReg64 r
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  initial : (out.readVReg128 0, out.readVReg128 1) = pack Spec.initial.words

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem init_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x84) :
    ∃ out, ObservedExecution base s out ∧ Initialized base s out := by
  let a := (s.writeReg64 .x9 (base + 0x3a0)).advancePC
  let b := (a.writeVReg128 0 (s.mem.readSimdSized .Q128 (base + 0x3a0))).writeVReg128 1
    (s.mem.readSimdSized .Q128 (base + 0x3b0))
  let c := b.advancePC
  let d := (c.writeReg64 .x4 (base + 0x2a0)).advancePC
  have adr := loaded_instruction base s ⟨33, by decide⟩ initialAddress code live pc (by decide +kernel)
  have aEval : (program base).evalInst initialAddress s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialAddress s = _
    simp [initialAddress, Arm64.execInstWithSvc, a, pc, BitVec.add_assoc]
  rw [aEval] at adr
  have aPc : a.pc = base + 0x88 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ld := loaded_instruction base a ⟨34, by decide⟩ initialLoad code live aPc (by decide +kernel)
  have readable : a.mem.canRead (a.readReg64 .x9) 32 = true := loaded_region_readable s.mem base code 928 32 (by decide)
  have lEval : (program base).evalInst initialLoad a = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialLoad a = _
    simp only [initialLoad, Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
      Arm64.SimdMemSize.bytes]
    change (if !a.mem.canRead (a.readReg64 .x9) 32 then _ else _) = _
    rw [readable]
    change (Arm64.simdLoadRegs .Q128 a.mem 2 0 (a.readReg64 .x9) a).advancePC = _
    have address : a.readReg64 .x9 = base + 0x3a0#64 := by rfl
    have memory : a.mem = s.mem := rfl
    have next : base + 0x3a0#64 + 16#64 = base + 0x3b0#64 := by simp [BitVec.add_assoc]
    rw [address, memory]
    simp only [Arm64.simdLoadRegs, Arm64.SimdMemSize.bytes, next]
    rfl
  rw [lEval] at ld
  have cPc : c.pc = base + 0x8c := by change a.pc + 4 = _; simp [aPc, BitVec.add_assoc]
  have k := loaded_instruction base c ⟨35, by decide⟩ constantAddress code live cPc (by decide +kernel)
  have kEval : (program base).evalInst constantAddress c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls constantAddress c = _
    simp [constantAddress, Arm64.execInstWithSvc, d, cPc, BitVec.add_assoc]
  rw [kEval] at k
  refine ⟨d, chain adr (chain ld k), ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_⟩⟩
  · change c.pc + 4 = _
    simp [cPc, BitVec.add_assoc]
  · intro r h4 h9
    cases r with
    | sp | xzr => rfl
    | gpr r =>
      have i4 : r ≠ 4#5 := fun h => h4 (congrArg Arm64.Reg.gpr h)
      have i9 : r ≠ 9#5 := fun h => h9 (congrArg Arm64.Reg.gpr h)
      simp [d, c, b, a, Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.writeVReg128, Arm64.RegFile.read, Arm64.RegFile.write, i4, i9]
  · exact (keep_vectors_vwrite _ 1 _ (by decide)).trans (keep_vectors_vwrite _ 0 _ (by decide))
  · exact initial_load_values base s.mem code


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem init_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x84) (pc' : t.pc = base + 0x84) (sp : s.sp = t.sp) :
    ∃ out other, PairedExecution base s t out other ∧ Initialized base s out ∧ Initialized base t other := by
  let a := (s.writeReg64 .x9 (base + 0x3a0)).advancePC
  let b := (a.writeVReg128 0 (s.mem.readSimdSized .Q128 (base + 0x3a0))).writeVReg128 1
    (s.mem.readSimdSized .Q128 (base + 0x3b0))
  let c := b.advancePC
  let d := (c.writeReg64 .x4 (base + 0x2a0)).advancePC
  let a' := (t.writeReg64 .x9 (base + 0x3a0)).advancePC
  let b' := (a'.writeVReg128 0 (t.mem.readSimdSized .Q128 (base + 0x3a0))).writeVReg128 1
    (t.mem.readSimdSized .Q128 (base + 0x3b0))
  let c' := b'.advancePC
  let d' := (c'.writeReg64 .x4 (base + 0x2a0)).advancePC
  have aEval : (program base).evalInst initialAddress s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialAddress s = _
    simp [initialAddress, Arm64.execInstWithSvc, a, pc, BitVec.add_assoc]
  have aEval' : (program base).evalInst initialAddress t = a' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialAddress t = _
    simp [initialAddress, Arm64.execInstWithSvc, a', pc', BitVec.add_assoc]
  have aPc : a.pc = base + 0x88 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have aPc' : a'.pc = base + 0x88 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have p1 := loaded_instruction_paired (base := base) (i := initialAddress) ⟨33,by decide⟩
    (show (program base).CodeLoaded s.mem from code) (show (program base).CodeLoaded t.mem from code')
    (show s.status = .Running from live) (show t.status = .Running from live') pc pc'
    (by decide +kernel) rfl (show s.sp = t.sp from sp)
    (by rw [aEval,aEval']; exact aPc.trans aPc'.symm) (by rw [aEval,aEval']; exact sp) rfl
  rw [aEval,aEval'] at p1
  have readable : a.mem.canRead (a.readReg64 .x9) 32 = true := loaded_region_readable s.mem base code 928 32 (by decide)
  have lEval : (program base).evalInst initialLoad a = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialLoad a = _
    simp only [initialLoad, Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
      Arm64.SimdMemSize.bytes]
    change (if !a.mem.canRead (a.readReg64 .x9) 32 then _ else _) = _
    rw [readable]
    change (Arm64.simdLoadRegs .Q128 a.mem 2 0 (a.readReg64 .x9) a).advancePC = _
    have address : a.readReg64 .x9 = base + 0x3a0#64 := by rfl
    have memory : a.mem = s.mem := rfl
    have next : base + 0x3a0#64 + 16#64 = base + 0x3b0#64 := by simp [BitVec.add_assoc]
    rw [address, memory]
    simp only [Arm64.simdLoadRegs, Arm64.SimdMemSize.bytes, next]
    rfl
  have readable' : a'.mem.canRead (a'.readReg64 .x9) 32 = true := loaded_region_readable t.mem base code' 928 32 (by decide)
  have lEval' : (program base).evalInst initialLoad a' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls initialLoad a' = _
    simp only [initialLoad, Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
      Arm64.SimdMemSize.bytes]
    change (if !a'.mem.canRead (a'.readReg64 .x9) 32 then _ else _) = _
    rw [readable']
    change (Arm64.simdLoadRegs .Q128 a'.mem 2 0 (a'.readReg64 .x9) a').advancePC = _
    have address : a'.readReg64 .x9 = base + 0x3a0#64 := by rfl
    have memory : a'.mem = t.mem := rfl
    have next : base + 0x3a0#64 + 16#64 = base + 0x3b0#64 := by simp [BitVec.add_assoc]
    rw [address, memory]
    simp only [Arm64.simdLoadRegs, Arm64.SimdMemSize.bytes, next]
    rfl
  have cPc : c.pc = base + 0x8c := by change a.pc + 4 = _; simp [aPc, BitVec.add_assoc]
  have cPc' : c'.pc = base + 0x8c := by change a'.pc + 4 = _; simp [aPc', BitVec.add_assoc]
  have p2 := loaded_instruction_paired (base := base) (i := initialLoad) ⟨34,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') aPc aPc'
    (by decide +kernel) rfl (show a.sp = a'.sp from sp)
    (by rw [lEval,lEval']; exact cPc.trans cPc'.symm) (by rw [lEval,lEval']; exact sp) rfl
  rw [lEval,lEval'] at p2
  have kEval : (program base).evalInst constantAddress c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls constantAddress c = _
    simp [constantAddress, Arm64.execInstWithSvc, d, cPc, BitVec.add_assoc]
  have kEval' : (program base).evalInst constantAddress c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls constantAddress c' = _
    simp [constantAddress, Arm64.execInstWithSvc, d', cPc', BitVec.add_assoc]
  have p3 := loaded_instruction_paired (base := base) (i := constantAddress) ⟨35,by decide⟩
    (show (program base).CodeLoaded c.mem from code) (show (program base).CodeLoaded c'.mem from code')
    (show c.status = .Running from live) (show c'.status = .Running from live') cPc cPc'
    (by decide +kernel) rfl (show c.sp = c'.sp from sp)
    (by rw [kEval,kEval']; change c.pc + 4 = c'.pc + 4; rw [cPc,cPc']) (by rw [kEval,kEval']; exact sp) rfl
  rw [kEval,kEval'] at p3
  have ready {u : Arm64.State} (loaded : (program base).CodeLoaded u.mem) (pos : u.pc = base + 0x84) :
      let a := (u.writeReg64 .x9 (base + 0x3a0)).advancePC
      let b := (a.writeVReg128 0 (u.mem.readSimdSized .Q128 (base + 0x3a0))).writeVReg128 1
        (u.mem.readSimdSized .Q128 (base + 0x3b0))
      let c := b.advancePC
      let d := (c.writeReg64 .x4 (base + 0x2a0)).advancePC
      Initialized base u d := by
    intro a b c d
    refine ⟨?_,rfl,rfl,rfl,rfl,?_,rfl,?_,rfl,?_⟩
    · change u.pc + 4 + 4 + 4 = _
      simp [pos,BitVec.add_assoc]
    · intro r h4 h9
      cases r with
      | sp | xzr => rfl
      | gpr r =>
        have i4 : r ≠ 4#5 := fun h => h4 (congrArg Arm64.Reg.gpr h)
        have i9 : r ≠ 9#5 := fun h => h9 (congrArg Arm64.Reg.gpr h)
        simp [d,c,b,a,Arm64.State.advancePC,Arm64.State.readReg64,Arm64.State.writeReg64,
          Arm64.State.writeVReg128,Arm64.RegFile.read,Arm64.RegFile.write,i4,i9]
    · exact (keep_vectors_vwrite _ 1 _ (by decide)).trans (keep_vectors_vwrite _ 0 _ (by decide))
    · exact initial_load_values base u.mem loaded
  exact ⟨_,_,p1.append (p2.append p3),ready code pc,ready code' pc'⟩

end Crypto.ARM64.SHA
