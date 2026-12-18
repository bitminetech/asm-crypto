import Proofs.BlsAggregate.X86Children
import Proofs.BlsAggregate.Fold

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

structure Public (o b : Cpu) : Prop where
  pc : o.rip = b.rip
  stack : o.regs.get .rsp = b.regs.get .rsp
  layout : header o = header b
  dest : (output o).base = (output b).base

structure LoopResources (o : Cpu) (a : Authority) : Prop where
  placed : Placed o
  auth : CodeAuthority instructions o.rip a
  code : ∀ {s : Cpu}, Preserves (layoutAt o) (savedMemory o) (byteView s.mem) → loaded instructions o.rip s
  target : ∀ c : Child, canonical (c.receiver o.rip) = true
  reject : canonical (o.rip + 433#64) = true
  repeatPC : canonical (o.rip + 354#64) = true
  push : ∀ {s : Cpu}, s.regs.get .rsp = (layoutAt o).low →
    ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p
  parse : ∀ {s i k p}, i < (header o).count → Parsing o i k p s →
    BlsG2Uncompress.X86_64.CallerResources hasADX (Child.parse.receiver o.rip) a s
  add : ∀ {s i p q}, Summing o i p q s →
    ∃ c : BlsG2Add.X86_64.Invocation (Child.add.receiver o.rip), c.cpu = s ∧ Subset c.authority a

def model (o : Cpu) (a : Authority) : LoopModel Cpu Event where
  path := Path hasADX o.rip a
  append := fun l r => l.append r
  ready := RoundReady o
  done := fun result s => match result with
    | .ok p => Compressing o p s
    | .error _ => Rejected o s
  nil := fun _ => .nil _


variable {o b s t u : Cpu} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {a d : Authority}

omit [FeatureProfile] in
theorem Public.positions (same : Public o b) (l : Position o i off s) (r : Position b i off t) :
    s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp := by
  have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
  exact ⟨by rw [l.pc,r.pc,same.pc],by rw [l.regs.stack,r.regs.stack,eq]⟩

def parseBound := 3 + BlsG2Uncompress.X86_64.instructionBound hasADX + 2
def sumBound := 4 + BlsG2Add.X86_64.traceBound + 4
def roundBound := parseBound + sumBound

theorem after_parse (A : LoopResources o a) (x : Decompressed o i k p s) :
    Path hasADX o.rip a s (parentTrace gate s) (tested s) := by
  exact .parent (gate_path _ _ _ x.position.pc x.position.live (by
    rw [x.position.pc,BitVec.add_assoc];exact A.reject) (A.code x.data.acc.stable) A.auth)

theorem parsed_pair (same : Public o b) (A : LoopResources o a) (B : LoopResources b d)
    (l : RoundReady o i (k::tail) p s) (r : RoundReady b i (k::tail) p t) :
    ∃ e x y, Path hasADX o.rip a s e (tested x) ∧ Path hasADX b.rip d t e (tested y) ∧
      e.length ≤ parseBound ∧ Decompressed o i k p x ∧ Decompressed b i k p y := by
  have pa := parse_path o.rip s _ l.position.pc l.position.live (A.target .parse)
    (A.code l.acc.stable) A.auth (A.push l.position.regs.stack)
  have ha := l.parse A.placed
  have pb := parse_path b.rip t _ r.position.pc r.position.live (B.target .parse)
    (B.code r.acc.stable) B.auth (B.push r.position.regs.stack)
  have hb := r.parse B.placed
  have ca : (header o).Cursor (byteView o.mem) i k tail := ⟨l.suffix⟩
  have cb : (header b).Cursor (byteView b.mem) i k tail := ⟨r.suffix⟩
  have one := A.parse ca.inside ha
  have two := B.parse cb.inside hb
  rw [← same.pc] at two
  rw [← same.pc] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := parse_children A.placed B.placed same.stack same.layout ha hb one two
  obtain ⟨pc,sp⟩ := same.positions l.position r.position
  obtain ⟨args,len⟩ := parse_public s t l.position.live r.position.live pc sp
  have gates := gate_events x y hx.position.live hy.position.live (same.positions hx.position hy.position).1
  have ga := after_parse A hx
  have gb := after_parse B hy
  rw [← args] at pb
  rw [← gates] at gb
  have rb := parser_run bx
  rw [same.pc] at rb pb
  refine ⟨_,x,y,.join (.join (.parent pa) (parser_run ax)) ga,.join (.join (.parent pb) rb) gb,?_,hx,hy⟩
  rw [List.length_append,List.length_append,len]
  have size : (parentTrace gate x).length = 2 := by rw [gate_bytes];rfl
  rw [size]
  exact Nat.add_le_add_right (Nat.add_le_add_left n _) _

#print axioms Public.positions
#print axioms after_parse
#print axioms parsed_pair

end Crypto.BlsAggregate.X86_64
