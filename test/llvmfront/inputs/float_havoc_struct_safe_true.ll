; ModuleID = 'float_havoc_struct_safe_true.c'
source_filename = "float_havoc_struct_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.s = type { i32, float, [2 x double] }

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12
@gs = dso_local global %struct.s { i32 3, float 1.500000e+00, [2 x double] [double 0.000000e+00, double -2.000000e+00] }, align 8, !dbg !17

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !38 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !41
  unreachable, !dbg !41
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local void @id(ptr dead_on_unwind noalias writable sret(%struct.s) align 8 %0, ptr noundef byval(%struct.s) align 8 %1) #0 !dbg !42 {
    #dbg_declare(ptr %1, !46, !DIExpression(), !47)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %1, i64 24, i1 false), !dbg !48
  ret void, !dbg !49
}

; Function Attrs: nocallback nofree nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !50 {
  %1 = alloca i32, align 4
  %2 = alloca %struct.s, align 8
  %3 = alloca %struct.s, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !53, !DIExpression(), !54)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %2, ptr align 8 @gs, i64 24, i1 false), !dbg !55
  %4 = getelementptr inbounds %struct.s, ptr %2, i32 0, i32 1, !dbg !56
  %5 = load float, ptr %4, align 4, !dbg !56
  %6 = fadd float %5, 1.000000e+00, !dbg !57
  %7 = getelementptr inbounds %struct.s, ptr %2, i32 0, i32 1, !dbg !58
  store float %6, ptr %7, align 4, !dbg !59
    #dbg_declare(ptr %3, !60, !DIExpression(), !61)
  call void @id(ptr dead_on_unwind writable sret(%struct.s) align 8 %3, ptr noundef byval(%struct.s) align 8 %2), !dbg !62
  %8 = getelementptr inbounds %struct.s, ptr %3, i32 0, i32 0, !dbg !63
  %9 = load i32, ptr %8, align 8, !dbg !63
  %10 = icmp ne i32 %9, 3, !dbg !65
  br i1 %10, label %11, label %12, !dbg !66

11:                                               ; preds = %0
  call void @reach_error(), !dbg !67
  br label %12, !dbg !67

12:                                               ; preds = %11, %0
  ret i32 0, !dbg !68
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!19}
!llvm.module.flags = !{!30, !31, !32, !33, !34, !35, !36}
!llvm.ident = !{!37}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_havoc_struct_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "7002a5f735f1c2193c3cc8cb4ce77c62")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !9, isLocal: true, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 32, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 4)
!12 = !DIGlobalVariableExpression(var: !13, expr: !DIExpression())
!13 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !14, isLocal: true, isDefinition: true)
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 96, elements: !15)
!15 = !{!16}
!16 = !DISubrange(count: 12)
!17 = !DIGlobalVariableExpression(var: !18, expr: !DIExpression())
!18 = distinct !DIGlobalVariable(name: "gs", scope: !19, file: !2, line: 9, type: !21, isLocal: false, isDefinition: true)
!19 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !20, splitDebugInlining: false, nameTableKind: None)
!20 = !{!0, !7, !12, !17}
!21 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "s", file: !2, line: 8, size: 192, elements: !22)
!22 = !{!23, !25, !27}
!23 = !DIDerivedType(tag: DW_TAG_member, name: "n", scope: !21, file: !2, line: 8, baseType: !24, size: 32)
!24 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!25 = !DIDerivedType(tag: DW_TAG_member, name: "f", scope: !21, file: !2, line: 8, baseType: !26, size: 32, offset: 32)
!26 = !DIBasicType(name: "float", size: 32, encoding: DW_ATE_float)
!27 = !DIDerivedType(tag: DW_TAG_member, name: "g", scope: !21, file: !2, line: 8, baseType: !28, size: 128, offset: 64)
!28 = !DICompositeType(tag: DW_TAG_array_type, baseType: !29, size: 128, elements: !5)
!29 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!30 = !{i32 7, !"Dwarf Version", i32 5}
!31 = !{i32 2, !"Debug Info Version", i32 3}
!32 = !{i32 1, !"wchar_size", i32 4}
!33 = !{i32 8, !"PIC Level", i32 2}
!34 = !{i32 7, !"PIE Level", i32 2}
!35 = !{i32 7, !"uwtable", i32 2}
!36 = !{i32 7, !"frame-pointer", i32 2}
!37 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!38 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 3, type: !39, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!39 = !DISubroutineType(types: !40)
!40 = !{null}
!41 = !DILocation(line: 3, column: 26, scope: !38)
!42 = distinct !DISubprogram(name: "id", scope: !2, file: !2, line: 10, type: !43, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !45)
!43 = !DISubroutineType(types: !44)
!44 = !{!21, !21}
!45 = !{}
!46 = !DILocalVariable(name: "x", arg: 1, scope: !42, file: !2, line: 10, type: !21)
!47 = !DILocation(line: 10, column: 22, scope: !42)
!48 = !DILocation(line: 10, column: 34, scope: !42)
!49 = !DILocation(line: 10, column: 27, scope: !42)
!50 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 11, type: !51, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !45)
!51 = !DISubroutineType(types: !52)
!52 = !{!24}
!53 = !DILocalVariable(name: "a", scope: !50, file: !2, line: 11, type: !21)
!54 = !DILocation(line: 11, column: 27, scope: !50)
!55 = !DILocation(line: 11, column: 31, scope: !50)
!56 = !DILocation(line: 11, column: 43, scope: !50)
!57 = !DILocation(line: 11, column: 45, scope: !50)
!58 = !DILocation(line: 11, column: 37, scope: !50)
!59 = !DILocation(line: 11, column: 39, scope: !50)
!60 = !DILocalVariable(name: "b", scope: !50, file: !2, line: 11, type: !21)
!61 = !DILocation(line: 11, column: 62, scope: !50)
!62 = !DILocation(line: 11, column: 66, scope: !50)
!63 = !DILocation(line: 11, column: 79, scope: !64)
!64 = distinct !DILexicalBlock(scope: !50, file: !2, line: 11, column: 77)
!65 = !DILocation(line: 11, column: 81, scope: !64)
!66 = !DILocation(line: 11, column: 77, scope: !50)
!67 = !DILocation(line: 11, column: 87, scope: !64)
!68 = !DILocation(line: 11, column: 102, scope: !50)
