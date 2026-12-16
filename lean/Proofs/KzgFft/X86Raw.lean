import Proofs.KzgFft.X86Returned

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)


structure Agreement (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  left : s.regs.get .rdi = t.regs.get .rdi
  right : s.regs.get .rsi = t.regs.get .rsi
  dest : s.regs.get .rdx = t.regs.get .rdx

namespace Add
open Crypto.Kzg.FrAdd.X86_64

def cost : Nat := program.length

theorem raw {l r : Address} {fa fb : Bool} (a : Invocation (receiver fa l .add)) (b : Invocation (receiver fb r .add))
    (base : l = r) (feature : fa = fb)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (Event), es.length = cost ∧
      Walk fa l a.authority a.cpu es (run a.cpu) ∧
      Walk fb r b.authority b.cpu es (run b.cpu) := by
  subst r
  subst fb
  obtain ⟨e,p⟩ := Crypto.Kzg.FrAdd.X86_64.Quotient.native_path a
  obtain ⟨g,q⟩ := Crypto.Kzg.FrAdd.X86_64.Quotient.native_path b
  have eq := public_trace p q ⟨a.pc.trans b.pc.symm,fun _ => ⟨same.left,same.right⟩,
    same.dest,same.stack⟩ a.pc
  subst g
  exact ⟨_,p.event_count,.add p,.add q⟩

end Add

namespace Sub
open Crypto.Kzg.FrSub.X86_64

def cost : Nat := program.length

theorem raw {l r : Address} {fa fb : Bool} (a : Invocation (receiver fa l .sub)) (b : Invocation (receiver fb r .sub))
    (base : l = r) (feature : fa = fb)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (Event), es.length = cost ∧
      Walk fa l a.authority a.cpu es (run a.cpu) ∧
      Walk fb r b.authority b.cpu es (run b.cpu) := by
  subst r
  subst fb
  obtain ⟨e,p⟩ := Crypto.Kzg.FrSub.X86_64.Quotient.native_path a
  obtain ⟨g,q⟩ := Crypto.Kzg.FrSub.X86_64.Quotient.native_path b
  have eq := public_trace p q ⟨a.pc.trans b.pc.symm,fun _ => ⟨same.left,same.right⟩,
    same.dest,same.stack⟩ a.pc
  subst g
  exact ⟨_,p.event_count,.sub p,.sub q⟩

end Sub

namespace Multiply
open Crypto.Kzg.FrMul.X86_64

def cost : Nat := program.length

theorem raw {l r : Address} {fa fb : Bool} (a : Invocation (receiver fa l .scale)) (b : Invocation (receiver fb r .scale))
    (base : l = r) (feature : fa = fb)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (Event), es.length = cost ∧
      Walk fa l a.authority a.cpu es (Crypto.ChaCha20.X86_64.execute program a.cpu) ∧
      Walk fb r b.authority b.cpu es (Crypto.ChaCha20.X86_64.execute program b.cpu) := by
  subst r
  subst fb
  have ptr : PublicPointers a.cpu b.cpu := ⟨same.stack,same.dest,same.left,same.right⟩
  obtain ⟨es,left⟩ := BatchInverse.X86_64.Multiply.native a
  obtain ⟨fs,right⟩ := BatchInverse.X86_64.Multiply.native b
  have e := left.observes.trans ((public_trace a.inputs b.inputs ptr).trans right.observes.symm)
  subst fs
  exact ⟨_,left.event_count,.mul left,.mul right⟩

end Multiply

end Crypto.Kzg.Fft.X86_64
